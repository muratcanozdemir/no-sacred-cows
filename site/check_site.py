"""Check the built site: every page carries the shared theme bar, every local link resolves, and no page narrates our
own process (the site states the current position only)."""
import re, sys
from pathlib import Path
from urllib.parse import urldefrag, unquote

root = Path(sys.argv[1] if len(sys.argv) > 1 else "_site").resolve()
HREF = re.compile(r'(?:href|src)="([^"]+)"')
PROCESS = re.compile(
    r"\b(used to say|used to read|previously (said|claimed|read)|no longer (says|claims)|"
    r"now says|we (have )?withdr[ae]w|withdrawn claim|earlier version|an earlier draft)\b", re.I)
bad = []
for page in root.rglob("*.html"):
    text = page.read_text(encoding="utf-8", errors="replace")
    if "muratcanozdemir.github.io/theme/v1/bar.js" not in text:
        bad.append(f"{page.relative_to(root)}: shared theme bar missing")
    for href in HREF.findall(text):
        if re.match(r"([a-z][a-z0-9+.-]*:|//|#)", href, re.I):
            continue
        path = unquote(urldefrag(href)[0])
        if not path:
            continue
        target = (root / path.lstrip("/")) if path.startswith("/") else (page.parent / path)
        target = target.resolve()
        if not (target.exists() or (target / "index.html").exists()):
            bad.append(f"{page.relative_to(root)}: broken link {href}")
    visible = re.sub(r"<(script|style).*?</\1>|<[^>]+>", " ", text, flags=re.S)
    for m in PROCESS.finditer(visible):
        bad.append(f"{page.relative_to(root)}: process language {m.group(0)!r}")
print("\n".join(bad) if bad else "site ok")
sys.exit(1 if bad else 0)
