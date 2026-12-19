"""site/berkeley/treatise.json from Project Gutenberg 4723, Part I.

    python3 -I site/berkeley/parse_gutenberg.py pg4723.txt

The headings in capitals and the notes are the edition's; notes are kept apart."""
import json, re, sys
from pathlib import Path

# the groups of sections are ours
STARTS = [1, 34, 85, 101, 135]

text = Path(sys.argv[1]).read_text(encoding="utf-8").replace("\r", "")
text = text[[m.start() for m in re.finditer(r"(?m)^\s*1\. ", text)][1]:text.index("*** END OF")]
marks, at = [], 0
for n in range(1, 157):
    m = re.compile(rf"(?m)^[ \t]*{n}\. ").search(text, at)
    assert m, n
    marks.append(m)
    at = m.end()
paras = []
for n, m in enumerate(marks, 1):
    body = " ".join(text[m.end():marks[n].start() if n < 156 else len(text)].split())
    notes = [x.strip() for x in re.findall(r"\[Note:((?:[^\[\]]|\[[^\]]*\])*)\]", body)]
    body = " ".join(re.sub(r"\[Note[.:](?:[^\[\]]|\[[^\]]*\])*\]", "", body).split())
    paras.append({"n": n, "section": sum(n >= s for s in STARTS), "text": body, "notes": notes})
Path(__file__).with_name("treatise.json").write_text(
    json.dumps(paras, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
print(len(paras), "sections", sum(len(p["notes"]) for p in paras), "notes")
