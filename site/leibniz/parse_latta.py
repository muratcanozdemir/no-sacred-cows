"""site/leibniz/monadology.json from the transcription of Latta's translation
(https://hume.ucdavis.edu/kant/MONADOLO.HTM).

    python3 -I site/leibniz/parse_latta.py MONADOLO.HTM

The bracketed words and the references to the Theodicy are Latta's page as it
stands."""
import json, re, sys
from html import unescape
from pathlib import Path

# the groups of sections are ours, not Leibniz's
STARTS = [1, 19, 31, 49, 61, 83]

raw = Path(sys.argv[1]).read_bytes()
try:
    page = raw.decode("utf-8")
except UnicodeDecodeError:
    page = raw.decode("cp1252")
text = " ".join(unescape(re.sub(r"<[^>]+>", " ", page)).split())
for wrong, right in (("oninto", "on into"), ("exis tence", "existence")):
    text = text.replace(wrong, right)

marks, at = [], 0
for n in range(1, 91):
    m = re.compile(rf"(?<![\w,]){n}\. (?=[A-Z\[])").search(text, at)
    assert m, n
    marks.append(m)
    at = m.end()
end = text.index("THE END", at)
paras = [{"n": n, "section": sum(n >= s for s in STARTS),
          "text": text[m.end():marks[n].start() if n < 90 else end].strip(), "notes": []}
         for n, m in enumerate(marks, 1)]
Path(__file__).with_name("monadology.json").write_text(
    json.dumps(paras, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
print(len(paras), "sections")
