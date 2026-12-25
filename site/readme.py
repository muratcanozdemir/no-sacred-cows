"""Write the counts in README.md from each author's JSON under site/: arguments, paragraphs and verdicts.
Only numbers are written; the prose around them is by hand. `python3 site/readme.py --check` fails if any is out
of date."""
import json, re, sys
from collections import Counter
from pathlib import Path

SITE = Path(__file__).resolve().parent
README = SITE.parent / "README.md"
ORDER = ["follows", "premise", "restates", "fails", "open"]
# each book's JSON of paragraphs; Spinoza's section states no counts
BOOKS = {"Hume": "enquiry", "Kant": "groundwork", "Descartes": "meditations", "Leibniz": "monadology",
         "Berkeley": "treatise", "Locke": "essay"}
PROOFS = ["Anselm", "Avicenna", "Aquinas", "Clarke", "Paley", "Godel"]


def load(slug, name):
    return json.loads((SITE / slug / f"{name}.json").read_text(encoding="utf-8"))


def sub(pattern, repl, text, what):
    text, n = re.subn(pattern, repl, text, count=1)
    if not n:
        sys.exit(f"README.md: cannot find {what}")
    return text


def number(pattern, value, text, what):
    return sub(pattern, lambda m: f"{m[1]}{value}{m[2]}", text, what)


def book(section, name, work):
    slug = name.lower()
    verdicts = load(slug, "verdicts")
    count = Counter(v["v"] for v in verdicts.values())
    section = number(r"()\d+(\s+arguments)", len(verdicts), section, f"{name}'s number of arguments")
    # Locke and Leibniz count sections of the text, not paragraphs
    if re.search(r"account\s+for\s+all\s+\d+", section):
        section = number(r"(account\s+for\s+all\s+(?:\d+\s+)?)\d+()", len(load(slug, work)), section,
                         f"{name}'s number of paragraphs")
    row = " | ".join(str(count[v]) for v in ORDER)
    return sub(r"(\| Follows \|[^\n]*\n\|[-|]+\|\n)\|[^\n]*\|", lambda m: f"{m[1]}| {row} |", section,
               f"{name}'s table of verdicts")


def proof(text, folder):
    count = Counter(v["v"] for v in load(folder.lower(), "verdicts").values())
    if count["open"]:
        sys.exit(f"{folder} has arguments not proved: give the table of proofs a column for them")
    cells = " | ".join(str(count[v]) for v in ORDER[:-1])
    return sub(rf"(\n\|[^|\n]*`{folder}/`\s*\|[^|\n]*\|)(?:\s*\d+\s*\|){{4}}", lambda m: f"{m[1]} {cells} |", text,
               f"{folder}'s row in the table of proofs")


def atoms():
    """The number of atoms in the table, which the prose states in several files."""
    table = (SITE.parent / "Fragmentation" / "Table.lean").read_text(encoding="utf-8")
    decl = re.search(r"(?s)inductive Atom\n(.*?)deriving", table)[1]
    return len(re.findall(r"\b\w+\b", decl.replace("|", " ")))


def stale_atoms():
    n, bad = atoms(), []
    for name in ["README.md", "Fragmentation/writeup.md", "Fragmentation/literature.md",
                 "site/theology/fragmentation/results.json", "site/theology.py"]:
        text = (SITE.parent / name).read_text(encoding="utf-8")
        found = re.findall(r"(\d+|[Tt]wenty-\w+)\s+atoms", text)
        words = {f"twenty-{w}": 20 + i for i, w in
                 enumerate("one two three four five six seven eight nine".split(), 1)}
        bad += [f"{name}: says {m} atoms, the table has {n}" for m in found
                if (int(m) if m.isdigit() else words.get(m.lower())) != n]
    return bad


def build(text):
    parts = re.split(r"(?m)^(?=## )", text)
    for name, work in BOOKS.items():
        found = [i for i, p in enumerate(parts) if p.startswith(f"## {name},")]
        if len(found) != 1:
            sys.exit(f"README.md: no single section for {name}")
        parts[found[0]] = book(parts[found[0]], name, work)
    text = "".join(parts)
    for folder in PROOFS:
        text = proof(text, folder)
    return text


if stale := stale_atoms():
    sys.exit("\n".join(stale))
old = README.read_text(encoding="utf-8")
new = build(old)
if "--check" in sys.argv:
    if old != new:
        print("README.md is out of date: run python3 site/readme.py"); sys.exit(1)
    print("readme ok")
else:
    README.write_text(new, encoding="utf-8"); print("wrote README.md")
