"""site/locke/essay.json from Project Gutenberg 10615: Book II, chapter 27.

    python3 -I site/locke/parse_gutenberg.py pg10615.txt

Section numbers are this edition's; the headings are left out."""
import json, re, sys
from pathlib import Path

# the groups of sections are ours
STARTS = [1, 11, 17, 28]

text = Path(sys.argv[1]).read_text(encoding="utf-8").replace("\r", "")
text = text[text.index("\nCHAPTER XXVII.\nOF IDENTITY AND DIVERSITY."):]
text = text[:text.index("\nCHAPTER XXVIII.")]

marks, at = [], 0
for n in range(1, 32):
    m = re.compile(rf"(?m)^{n}\.(?: .*(?:\n.+)*)?$").search(text, at)
    assert m, n
    marks.append(m)
    at = m.end()

paras = []
for n, m in enumerate(marks, 1):
    body = text[m.end():marks[n].start() if n < 31 else len(text)].strip()
    body = "\n\n".join(" ".join(p.split()) for p in re.split(r"\n\s*\n", body))
    paras.append({"n": n, "label": f"§{n}", "section": sum(n >= s for s in STARTS), "text": " ".join(body.split()), "notes": []})

Path(__file__).with_name("essay.json").write_text(
    json.dumps(paras, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
print(len(paras), "sections")
