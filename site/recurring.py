"""Write RECURRING.md from site/recurring.json, checking that every premise named there exists in its author's
premises.json. `python3 site/recurring.py --check` fails if RECURRING.md is out of date or a premise is missing."""
import json, sys
from pathlib import Path

SITE = Path(__file__).resolve().parent
OUT = SITE.parent / "RECURRING.md"


def premises(author):
    path = SITE / "premises.json" if author == "spinoza" else SITE / author / "premises.json"
    return {p["title"]: p for p in json.loads(path.read_text(encoding="utf-8"))}


def build():
    groups = json.loads((SITE / "recurring.json").read_text(encoding="utf-8"))
    cache, lines = {}, [
        "# Premises that recur across philosophers", "",
        "Written by `python3 site/recurring.py`; do not edit by hand. Each group is a family of",
        "premises with a shared core. Calling two of them the same family is our identification,",
        "a premise and not a result: the column on the right says how they differ, and nothing is",
        "derived from one to the other. Premises are those listed in each philosopher's",
        "`premises.json`; the proofs and the site keep the philosophers apart.", ""]
    missing = []
    for g in groups:
        lines += [f"## {g['title']}", "", g["shared"], "", "| Philosopher | Premise | As stated here | How it differs |", "|---|---|---|---|"]
        for m in g["members"]:
            table = cache.setdefault(m["author"], premises(m["author"]))
            p = table.get(m["premise"])
            if p is None:
                missing.append(f"{m['author']}: no premise titled {m['premise']!r}")
                continue
            lines.append(f"| {m['author'].capitalize()} | {p['title']} | {p['premise']} | {m['differs']} |")
        lines.append("")
    return "\n".join(lines), missing


text, missing = build()
if missing:
    print("\n".join(missing)); sys.exit(1)
if "--check" in sys.argv:
    if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
        print("RECURRING.md is out of date: run python3 site/recurring.py"); sys.exit(1)
    print("recurring ok")
else:
    OUT.write_text(text, encoding="utf-8"); print(f"wrote {OUT.name}")
