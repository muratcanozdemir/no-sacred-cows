"""Check each <Philosopher>/literature.md against the project rules: it names the text and its translation (or says
there is none), and it says how much of each source was read."""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEXT = re.compile(r"translat|\btr\.|no translator|wrote in English|written in English|in English, so", re.I)
HOW_READ = re.compile(r"how much was read|^\|[^|\n]*\|\s*Read\b|\bRead\b\s*\|", re.I | re.M)

bad = []
for lit in sorted(ROOT.glob("*/literature.md")):
    name = lit.parent.name
    text = lit.read_text(encoding="utf-8")
    head = "\n".join(text.splitlines()[:60])
    if not TEXT.search(head):
        bad.append(f"{name}: literature.md does not name the text or translation in its first 60 lines")
    if not HOW_READ.search(text) and not re.search(r"\b(read in full|read only|second hand)\b", text, re.I):
        bad.append(f"{name}: literature.md does not say how much of each source was read")
print("\n".join(bad) if bad else "literature ok")
sys.exit(1 if bad else 0)
