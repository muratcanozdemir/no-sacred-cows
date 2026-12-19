"""One-off: Project Gutenberg 9662 (the Enquiry, public domain) to enquiry.json.

    python3 -I site/hume/parse_enquiry.py path/to/pg9662.txt > site/hume/enquiry.json
"""
import json, re, sys

ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII"]


def parse(path):
    lines = open(path, encoding="utf-8").read().replace("\r", "").split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith("1. Moral philosophy"))
    end = next(i for i, l in enumerate(lines) if i > start and l.strip() == "INDEX")
    out, section, note = [], 1, False
    for line in lines[start:end]:
        if m := re.match(r"SECTION ([IVX]+)\.", line):
            section, note = ROMAN.index(m[1]) + 1, False
            heading = True
            continue
        if re.match(r"    \[\d+\]", line):
            note = True
            out[-1]["notes"].append([])
        elif note and line and not line.startswith(" "):
            note = False
        if note:
            out[-1]["notes"][-1].append(line)
        elif (m := re.match(r"(\d+)\. ", line)) and int(m[1]) == len(out) + 1:
            out.append({"n": len(out) + 1, "section": section, "text": [line[m.end():]], "notes": []})
        elif line.strip() and not re.match(r"(PART [IVX]+\.?|OF [A-Z ,]+\.?|[A-Z][A-Z ,;.]+)$", line.strip()):
            out[-1]["text"].append(line)
    flat = lambda ls: re.sub(r"\s+", " ", " ".join(ls)).replace("_", "").replace("--", "—").strip()
    for p in out:
        p["text"] = flat(p["text"])
        p["notes"] = [re.sub(r"^\[\d+\] ", "", flat(n)) for n in p["notes"]]
    assert len(out) == 132, len(out)
    return out


if __name__ == "__main__":
    json.dump(parse(sys.argv[1]), sys.stdout, ensure_ascii=False, indent=0)
