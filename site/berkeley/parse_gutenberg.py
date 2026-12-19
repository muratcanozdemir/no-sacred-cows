"""site/berkeley/treatise.json from Project Gutenberg 4723: the Introduction,
numbered from 1001, and Part I.

    python3 -I site/berkeley/parse_gutenberg.py pg4723.txt

The headings in capitals and the notes are the edition's; notes are kept apart."""
import json, re, sys
from pathlib import Path

# the groups of sections are ours
STARTS = [1, 34, 85, 101, 135]

text = Path(sys.argv[1]).read_text(encoding="utf-8").replace("\r", "")
starts = [m.start() for m in re.finditer(r"(?m)^\s*1\. ", text)]
intro = text[starts[0]:starts[1]]
intro = intro[:intro.index("OF THE PRINCIPLES OF HUMAN KNOWLEDGE")]
text = text[starts[1]:text.index("*** END OF")]


def sections(text, count, section, offset, label):
    marks, at = [], 0
    for n in range(1, count + 1):
        m = re.compile(rf"(?m)^[ \t]*{n}\. ").search(text, at)
        assert m, n
        marks.append(m)
        at = m.end()
    for n, m in enumerate(marks, 1):
        body = " ".join(text[m.end():marks[n].start() if n < count else len(text)].split())
        notes = [x.strip() for x in re.findall(r"\[Note(?: \d)?:((?:[^\[\]]|\[[^\]]*\])*)\]", body)]
        body = " ".join(re.sub(r"\[(?:Note|Vide)(?: \d)?[.:]?(?:[^\[\]]|\[[^\]]*\])*\]", "", body).split())
        yield {"n": offset + n, "label": f"{label}{n}", "section": section(n), "text": body, "notes": notes}


paras = [*sections(intro, 25, lambda n: 0, 1000, "Introduction "),
         *sections(text, 156, lambda n: sum(n >= s for s in STARTS), 0, "")]
Path(__file__).with_name("treatise.json").write_text(
    json.dumps(paras, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
print(len(paras), "sections", sum(len(p["notes"]) for p in paras), "notes")
