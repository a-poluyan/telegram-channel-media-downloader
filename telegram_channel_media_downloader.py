import argparse
import errno
import json
import os
import re
import sys
from contextlib import ExitStack, contextmanager
from datetime import datetime, timedelta
from itertools import islice
from math import ceil
from pathlib import Path
from shutil import get_terminal_size
from time import monotonic
from typing import Iterator
from urllib.parse import urlsplit
from uuid import uuid4

from playwright.sync_api import Error as PlaywrightError
from playwright.sync_api import TimeoutError as PlaywrightTimeoutError
from playwright.sync_api import BrowserType, Locator, Page, sync_playwright


TELEGRAM = 'https://web.telegram.org/a/'
CHAT_FRAGMENT_PATTERN = r'(-?[0-9]+)(?:_([0-9]+))?(?:_(?:thread|pinned|scheduled))?'
DEFAULT_LIMIT = 5
CARD_ID_PREFIX = 'shared-mediamessage-'
CARDS = (
    '#RightColumn .shared-media-transition .Transition_slide-active '
    f'.Media[id^="{CARD_ID_PREFIX}"]'
    ':not(.Transition_slide-from *, .Transition_slide-to *, .Transition_slide-inactive *)'
)
VIEWER = '#MediaViewer[open]'
EXTENSIONS = {
    'image/jpeg': 'jpg',
    'image/png': 'png',
    'image/webp': 'webp',
    'image/avif': 'avif',
    'image/gif': 'gif',
    'video/mp4': 'mp4',
    'video/webm': 'webm',
    'video/quicktime': 'mov',
}

# Web A помечает превью параметром size. Полное медиа использует ключ без параметров.
TRACK_FULL_MEDIA = r"""(() => {
    if (location.origin !== 'https://web.telegram.org' || !location.pathname.startsWith('/a/')) return;
    const fullMediaKey = /^(?:photo|document)-?\d+$/;
    const fullBlobs = new WeakSet();
    const fullUrls = new Map();
    const fullResponses = new WeakSet();
    const galleryCounts = new Map();
    const galleryKey = (peer, thread) => `${peer}:${thread ?? -1}`;
    const chatPattern = new RegExp(CHAT_FRAGMENT_PATTERN);

    window.telegramGalleryCount = () => {
        const chat = chatPattern.exec(location.hash.slice(1));
        return chat ? galleryCounts.get(galleryKey(chat[1], chat[2])) : undefined;
    };

    const match = Cache.prototype.match;
    Cache.prototype.match = function (request, options) {
        const result = match.call(this, request, options);
        const address = typeof request === 'string' ? request : request?.url;
        if (!address?.startsWith(`${location.origin}/`) ||
            !fullMediaKey.test(address.slice(location.origin.length + 1))) return result;
        return result.then(response => {
            if (response) fullResponses.add(response);
            return response;
        });
    };

    const readBlob = Response.prototype.blob;
    Response.prototype.blob = function () {
        const result = readBlob.call(this);
        if (!fullResponses.has(this)) return result;
        return result.then(blob => {
            fullBlobs.add(blob);
            return blob;
        });
    };

    const NativeBlob = window.Blob;
    window.Blob = new Proxy(NativeBlob, {
        construct(target, args, newTarget) {
            const blob = Reflect.construct(target, args, newTarget);
            if (args[0]?.length === 1 && fullBlobs.has(args[0][0])) fullBlobs.add(blob);
            return blob;
        },
    });

    window.Worker = class extends Worker {
        pendingRequests = new Map();

        constructor(...args) {
            super(...args);
            this.addEventListener('message', ({ data }) => {
                if (!Array.isArray(data?.payloads)) return;
                for (const item of data.payloads) {
                    if (item.type !== 'methodResponse') continue;
                    const gallery = this.pendingRequests.get(item.messageId);
                    if (!this.pendingRequests.delete(item.messageId)) continue;
                    if (gallery === null) {
                        const blob = item.response?.dataBlob;
                        if (blob instanceof NativeBlob) fullBlobs.add(blob);
                    } else {
                        const count = item.response?.totalCount;
                        if (Number.isSafeInteger(count) && count >= 0) galleryCounts.set(gallery, count);
                    }
                }
            });
        }

        postMessage(message, ...options) {
            if (Array.isArray(message?.payloads)) {
                for (const item of message.payloads) {
                    if (item.type !== 'callMethod' || !item.messageId) continue;
                    const request = item.args?.[0];
                    if (item.name === 'downloadMedia' &&
                        typeof request?.url === 'string' && fullMediaKey.test(request.url) &&
                        request.start === undefined && request.end === undefined) {
                        // У запроса полного файла нет ключа галереи.
                        this.pendingRequests.set(item.messageId, null);
                    } else if (item.name === 'searchMessagesInChat' && request?.type === 'media' && request.peer?.id &&
                        !request.offsetId && !request.query && !request.fromPeer && !request.isSavedDialog) {
                        this.pendingRequests.set(item.messageId, galleryKey(request.peer.id, request.threadId));
                    }
                }
            }
            return super.postMessage(message, ...options);
        }
    };

    const createObjectURL = URL.createObjectURL;
    URL.createObjectURL = function (blob) {
        const url = createObjectURL.call(this, blob);
        if (fullBlobs.has(blob) && blob.size) fullUrls.set(url, blob.type);
        return url;
    };
    window.telegramFullMediaMime = url => fullUrls.get(url);
})();""".replace('CHAT_FRAGMENT_PATTERN', json.dumps(f'^{CHAT_FRAGMENT_PATTERN}$'))

READ_MEDIA = r"""viewerSelector => {
    const viewer = document.querySelector(viewerSelector);
    const content = viewer?.querySelector('.MediaViewerSlide--active .MediaViewerContent');
    if (!content) return null;
    if (content.querySelector('.protector, .is-protected')) {
        return { error: 'Telegram ограничил сохранение этого медиа.' };
    }

    const video = content.querySelector('.VideoPlayer video');
    // В настольном Web A Telegram разрешает перетаскивать только фото без защиты.
    const photo = content.querySelector(':scope > div:first-child > img[draggable="true"]');
    const address = video ? (video.getAttribute('src') || video.currentSrc) : photo?.currentSrc;
    if (!address) return null;
    const url = new URL(address, location.href);
    if (url.origin !== location.origin) return { error: 'Ссылка blob принадлежит другому сайту.' };
    if (url.protocol === 'blob:') {
        const mime = window.telegramFullMediaMime?.(url.href);
        return mime ? { url: url.href, mime } : null;
    }
    // У полного потока Web A в адресе стоит document<ID> без параметра size.
    const streamParameters = ['account', 'fileSize', 'mimeType'];
    if (video && url.protocol === 'https:' && /^\/a\/progressive\/document-?\d+$/.test(url.pathname) &&
        [...url.searchParams.keys()].every(key => streamParameters.includes(key))) {
        return { stream: url.href };
    }
    return null;
}"""

READ_VIDEO_STREAM = r"""async url => {
    // Service worker Web A отдаёт не более 512 КиБ за один запрос.
    const partSize = 512 * 1024;
    const parallelParts = 4;
    const cancellation = new AbortController();

    async function readPart(start, expectedTotal, expectedMime) {
        const lastByte = Math.min(start + partSize, expectedTotal ?? Infinity) - 1;
        const response = await fetch(url, {
            headers: { Range: `bytes=${start}-${lastByte}` }, redirect: 'error',
            signal: AbortSignal.any([cancellation.signal, AbortSignal.timeout(60_000)]),
        });
        const range = /^bytes (\d+)-(\d+)\/(\d+)$/.exec(response.headers.get('Content-Range') || '');
        const total = Number(range?.[3]);
        const end = Math.min(lastByte, total - 1);
        const mime = (response.headers.get('Content-Type') || '').split(';')[0].trim().toLowerCase();
        if (response.status !== 206 || Number(range?.[1]) !== start || Number(range?.[2]) !== end ||
            !Number.isSafeInteger(total) || total <= start || !mime.startsWith('video/') ||
            (expectedTotal !== undefined && (total !== expectedTotal || mime !== expectedMime))) {
            throw new Error('Telegram вернул неполный или неподтверждённый блок видео.');
        }
        const blob = await response.blob();
        if (blob.size !== end - start + 1) throw new Error('Блок видео повреждён.');
        return { blob, total, mime };
    }

    try {
        const first = await readPart(0);
        const parts = [first.blob];
        let nextStart = first.blob.size;
        async function readRemaining() {
            while (nextStart < first.total) {
                const start = nextStart;
                nextStart += partSize;
                const part = await readPart(start, first.total, first.mime);
                parts[start / partSize] = part.blob;
            }
        }
        const remainingParts = Math.ceil((first.total - nextStart) / partSize);
        await Promise.all(Array.from({ length: Math.min(parallelParts, remainingParts) }, readRemaining));
        const blob = new Blob(parts, { type: first.mime });
        if (blob.size !== first.total) throw new Error('Получены не все байты видео.');
        const blobUrl = URL.createObjectURL(blob);
        if (window.telegramLastVideoBlob) URL.revokeObjectURL(window.telegramLastVideoBlob);
        window.telegramLastVideoBlob = blobUrl;
        return { url: blobUrl, mime: first.mime };
    } finally {
        cancellation.abort();
    }
}"""

SAVE_BLOB = """name => {
    const link = document.createElement('a');
    link.href = location.href;
    link.download = name;
    link.click();
}"""

NEW_CARD_IDS = """([selector, seenIds]) => {
    const seen = new Set(seenIds);
    const ids = [...document.querySelectorAll(selector)].map(card => card.id);
    const newIds = [...new Set(ids)].filter(id => !seen.has(id));
    return newIds.length ? newIds : null;
}"""

GALLERY_COUNT = '() => window.telegramGalleryCount?.() ?? null'

WAIT_FOR_GALLERY = r"""async selector => {
    const deadline = performance.now() + 5000;
    let previous = '';
    let stableSince = 0;
    while (performance.now() < deadline) {
        const cards = document.querySelectorAll(selector);
        const first = cards[0];
        const now = performance.now();
        const current = first && [first.id, cards[cards.length - 1].id, cards.length,
            first.closest('.Profile')?.scrollTop].join(':');
        if (current !== previous) {
            previous = current;
            stableSince = now;
        } else if (current && now - stableSince >= 500) {
            return;
        }
        await new Promise(resolve => setTimeout(resolve, 50));
    }
    throw new Error('Галерея Telegram продолжает обновляться.');
}"""


def save_blob(page: Page, preview: Page, folder: Path, message_id: str) -> Path:
    try:
        item = page.wait_for_function(
            READ_MEDIA, arg=VIEWER, polling=50, timeout=12_000,
        ).json_value()
    except PlaywrightTimeoutError as error:
        raise RuntimeError('За 12 секунд не подтверждена ссылка на полную версию.') from error
    if message := item.get('error'):
        raise RuntimeError(message)

    if stream := item.get('stream'):
        item = page.evaluate(READ_VIDEO_STREAM, stream)
    url, mime = item['url'], item['mime']
    extension = EXTENSIONS.get(mime)
    if not extension:
        raise RuntimeError(f'Неподдерживаемый тип файла: {mime or "не определён"}.')

    name = f'telegram-{message_id}-{uuid4().hex}.{extension}'
    preview.goto(url, wait_until='domcontentloaded', timeout=30_000)
    if preview.url != url:
        raise RuntimeError('В соседней вкладке не открылся нужный blob.')
    with preview.expect_download(predicate=lambda download: download.url == url, timeout=30_000) as event:
        preview.evaluate(SAVE_BLOB, name)

    destination = folder / name
    event.value.save_as(destination)
    return destination


def gallery_ids(page: Page, cards: Locator) -> Iterator[str]:
    seen = set()
    while True:
        # Обработка карточки сама может прокрутить панель и подгрузить следующую порцию.
        criteria = [CARDS, list(seen)]
        new_ids = page.evaluate(NEW_CARD_IDS, criteria)
        if not new_ids:
            page.bring_to_front()
            cards.last.evaluate("""async card => {
                const profile = card.closest('.Profile');
                if (!profile) return;
                const bottom = profile.scrollHeight - profile.clientHeight;
                if (bottom > 0 && profile.scrollTop >= bottom - 1) {
                    profile.scrollTop = bottom - Math.min(profile.clientHeight, 200);
                    await new Promise(resolve => requestAnimationFrame(resolve));
                }
                profile.scrollTop = profile.scrollHeight;
            }""")
            try:
                new_ids = page.wait_for_function(
                    NEW_CARD_IDS, arg=criteria, polling=150, timeout=6_000,
                ).json_value()
            except PlaywrightTimeoutError:
                return
        seen.update(new_ids)
        yield from new_ids


@contextmanager
def console_redraw() -> Iterator[bool]:
    if not sys.stdout.isatty():
        yield False
        return
    if os.name != 'nt':
        yield True
        return

    from ctypes import WinDLL, byref
    from ctypes.wintypes import DWORD, HANDLE
    from msvcrt import get_osfhandle

    kernel = WinDLL('kernel32')
    handle = HANDLE(get_osfhandle(sys.stdout.fileno()))
    mode = DWORD()
    # ENABLE_PROCESSED_OUTPUT | ENABLE_VIRTUAL_TERMINAL_PROCESSING
    enabled = bool(kernel.GetConsoleMode(handle, byref(mode)) and kernel.SetConsoleMode(handle, mode.value | 0x0005))
    try:
        yield enabled
    finally:
        if enabled:
            kernel.SetConsoleMode(handle, mode)


class ProgressLines:
    def __init__(self, gallery_count: int | None, *, redraw: bool) -> None:
        self.gallery_count = '—' if gallery_count is None else str(gallery_count)
        self.redraw = redraw
        self.started = monotonic()
        self.last_file = '—'
        self.rows: tuple[str, str] | None = None

    def update(self, done: int, total: int | None, *, finished: bool = False) -> None:
        eta = 'уточняется'
        percent = 0
        if total is None:
            percentage, processed, left = '—%', str(done), '—'
        else:
            total = max(total, done)
            left = str(total - done)
            percent = 100 if finished else min(99, 100 * done // max(total, 1))
            if finished:
                eta = '0:00:00'
            elif 0 < done < total:
                seconds = ceil((monotonic() - self.started) * (total - done) / done)
                eta = str(timedelta(seconds=seconds))
            percentage, processed = f'{percent}%', f'{done}/{total}'

        first = f'Всего: {self.gallery_count} | {percentage} | Обработано: {processed} | Осталось: {left} ({eta})'
        second = f'Последний файл: {self.last_file}'
        already_drawn = self.rows is not None
        self.rows = first, second
        if self.redraw:
            # Оставляем один столбец, чтобы курсор не перенёсся на третью строку.
            columns = max(1, get_terminal_size().columns - 1)
            if len(first) > columns:
                first = f'Всего: {self.gallery_count} | {percentage} | Ост.: {left} ({eta})'
            width = min(20, columns - len(first) - 3)
            if width > 0:
                filled = percent * width // 100
                first += ' [' + '#' * filled + '-' * (width - filled) + ']'
            if len(second) > columns:
                second = second[:columns - 1] + '…'
            first = first[:columns]
            if already_drawn:
                print(f'\x1b[1F\x1b[2K{first}\x1b[1E\x1b[2K{second}', end='', flush=True)
            else:
                print(f'{first}\n{second}', end='', flush=True)

    def finish(self) -> None:
        if self.redraw:
            print(flush=True)
        elif self.rows is not None:
            print(*self.rows, sep='\n', flush=True)


def save_latest(page: Page, folder: Path, start: int = 1, limit: int | None = DEFAULT_LIMIT) -> tuple[int, int, bool]:
    page.bring_to_front()
    viewer = page.locator(VIEWER)
    if viewer.is_visible():
        raise RuntimeError('Закройте окно просмотра в Telegram перед запуском.')

    cards = page.locator(CARDS)
    first_card = cards.first
    try:
        first_card.wait_for(state='visible', timeout=5_000)
    except PlaywrightTimeoutError as error:
        wait_error = error
    else:
        wait_error = None
        first_card.evaluate("card => card.closest('.Profile')?.scrollTo({ top: 0, behavior: 'instant' })")
        # Telegram может заменить видимые карточки после включения вкладки «Медиа».
        page.evaluate(WAIT_FOR_GALLERY, CARDS)
    gallery_count = page.evaluate(GALLERY_COUNT)
    if wait_error is not None and gallery_count != 0:
        raise wait_error

    planned = limit
    if gallery_count is not None:
        remaining = max(0, gallery_count - start + 1)
        planned = remaining if limit is None else min(remaining, limit)

    stop = None if limit is None else start - 1 + limit
    selected = islice(gallery_ids(page, cards), start - 1, stop)
    preview = None
    chat = page.url
    saved = 0
    processed = 0
    stop_reason = None
    last_skip = None
    with console_redraw() as redraw:
        progress = ProgressLines(gallery_count, redraw=redraw)
        try:
            if wait_error is not None:
                progress.update(0, 0, finished=True)
                return 0, 0, False
            progress.update(0, planned)
            for index, card_id in enumerate(selected, start=start):
                if page.url != chat or viewer.is_visible() or (preview and preview.is_closed()):
                    stop_reason = 'Изменились чат, окно просмотра или соседняя вкладка.'
                    break
                if preview is None:
                    preview = page.context.new_page()
                    page.bring_to_front()

                card = cards.and_(page.locator(f'[id={json.dumps(card_id)}]'))
                try:
                    card.evaluate("card => card.scrollIntoView({ block: 'center', behavior: 'instant' })", timeout=5_000)
                except PlaywrightError as error:
                    stop_reason = f'Карточка [№{index}] недоступна в галерее. {str(error).splitlines()[0]}'
                    break
                try:
                    try:
                        card.click(timeout=1_000)
                    except PlaywrightTimeoutError:
                        card.evaluate('card => card.click()', timeout=1_000)
                    viewer.wait_for(state='visible', timeout=5_000)
                except PlaywrightError as error:
                    stop_reason = f'Не открылся просмотрщик для [№{index}]. {str(error).splitlines()[0]}'
                    break

                processed += 1
                try:
                    message_id = re.sub(r'[^0-9-]', '', card_id.removeprefix(CARD_ID_PREFIX))
                    destination = save_blob(page, preview, folder, message_id)
                except (PlaywrightError, OSError, RuntimeError) as error:
                    last_skip = f'[№{index}] {str(error).splitlines()[0]}'
                else:
                    saved += 1
                    progress.last_file = f'[№{index}] {destination.name}'
                progress.update(processed, planned)
                try:
                    if viewer.is_visible():
                        viewer.locator('.MediaViewerActions button:has(.icon-close)').click(timeout=5_000)
                        viewer.wait_for(state='hidden', timeout=5_000)
                except PlaywrightError as error:
                    stop_reason = f'Не удалось закрыть просмотрщик после [№{index}]. {str(error).splitlines()[0]}'
                    break
            else:
                if planned is None or processed >= planned:
                    progress.update(processed, processed, finished=True)
        finally:
            progress.finish()
    if stop_reason:
        print(f'Обработка остановлена. {stop_reason}')
    if last_skip:
        print(f'Последний пропуск {last_skip}')
    if preview and saved and not preview.is_closed():
        preview.bring_to_front()
    return saved, processed, stop_reason is not None


def positive_integer(value: str) -> int:
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError('Укажите целое число от 1.')
    return number


def media_limit(value: str) -> int | None:
    return None if value.lower() == 'all' else positive_integer(value)


def open_telegram(
    browsers: ExitStack, chromium: BrowserType, profile: Path, url: str, *, headless: bool,
) -> Page:
    context = browsers.enter_context(chromium.launch_persistent_context(
        profile, channel='chrome', headless=headless, accept_downloads=True, no_viewport=not headless,
    ))
    page = context.pages[0] if context.pages else context.new_page()
    page.add_init_script(TRACK_FULL_MEDIA)
    page.goto(url)
    return page


def selected_channel_url(page: Page) -> str:
    # Пока Python ждёт Enter, Playwright может ещё не обработать событие навигации.
    url = page.evaluate('() => location.href')
    if not url.startswith(TELEGRAM) or not re.fullmatch(CHAT_FRAGMENT_PATTERN, urlsplit(url).fragment):
        raise RuntimeError('Откройте канал во вкладке Chrome, которую запустил скрипт.')
    return url


def open_media_tab(page: Page) -> None:
    tabs = page.locator('#RightColumn .shared-media-tabs')
    media = tabs.locator('.TabList > :not([aria-hidden])').filter(
        has_text=re.compile(r'^(?:Медиа|Media)$', re.IGNORECASE),
    )
    try:
        if not tabs.is_visible():
            page.locator('.MiddleHeader .chat-info-wrapper .ChatInfo .info').click(timeout=20_000)
        media.click(timeout=20_000)
    except PlaywrightTimeoutError as error:
        raise RuntimeError('Не удалось открыть «Медиа» после перезапуска Chrome. '
                           'Запустите с --show-window и откройте вкладку вручную.') from error


@contextmanager
def run_folder(parent: Path) -> Iterator[Path]:
    name = datetime.now().strftime('tg-media_%Y-%m-%d_%H-%M-%S')
    folder = parent / name
    suffix = 1
    while True:
        try:
            folder.mkdir()
        except FileExistsError:
            suffix += 1
            folder = parent / f'{name}_{suffix:02d}'
        else:
            break

    try:
        yield folder
    finally:
        try:
            folder.rmdir()
        except OSError as error:
            if error.errno not in (errno.ENOENT, errno.ENOTEMPTY, errno.EEXIST):
                print(f'Не удалось удалить папку {folder}. {error.strerror}', file=sys.stderr)


def main() -> int:
    script_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description='Сохраняет медиа Telegram Web A по ссылкам blob.')
    parser.add_argument('--start', type=positive_integer, default=1,
                        help='Номер первой карточки в «Медиа», от новых к старым (по умолчанию 1).')
    parser.add_argument('--limit', type=media_limit, default=DEFAULT_LIMIT,
                        help=f'Число карточек или all до конца галереи (по умолчанию {DEFAULT_LIMIT}).')
    parser.add_argument('--show-window', action='store_true',
                        help='Оставить окно Chrome открытым во время обработки.')
    args = parser.parse_args()
    profile = script_dir.parent / 'tmp' / 'telegram-playwright-profile'

    with run_folder(script_dir) as folder, sync_playwright() as playwright, ExitStack() as browsers:
        page = open_telegram(browsers, playwright.chromium, profile, TELEGRAM, headless=False)
        if args.show_window:
            input('В Chrome войдите в Telegram и откройте нужный чат → «Медиа». Затем нажмите Enter здесь. ')
        else:
            input('В Chrome войдите в Telegram и откройте нужный канал. Затем нажмите Enter здесь. ')
            channel_url = selected_channel_url(page)
            browsers.close()
            print('Открываю выбранный канал без окна Chrome…', flush=True)
            page = open_telegram(browsers, playwright.chromium, profile, channel_url, headless=True)
            open_media_tab(page)

        saved, processed, interrupted = save_latest(page, folder, args.start, args.limit)
        if args.limit is not None and processed < args.limit:
            print(f'Обработано {processed} из запрошенных {args.limit} карточек с позиции {args.start}.')
        location = f' Папка {folder}' if saved else ''
        print(f'Сохранено файлов: {saved}.{location}')
        if interrupted:
            print(f'Для продолжения укажите --start {args.start + processed}.')
        elif processed:
            print(f'Для следующей партии укажите --start {args.start + processed}.')
        if args.show_window:
            input('Нажмите Enter, чтобы закрыть окно Chrome. ')
        return 0 if not interrupted and saved and saved == processed else 1


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, PlaywrightError, RuntimeError) as error:
        raise SystemExit(f'Ошибка. {str(error).splitlines()[0]}') from None
