"""One-off: Project Gutenberg 5682 (Abbott's Groundwork, public domain) to groundwork.json.

    python3 -I site/kant/parse_abbott.py path/to/pg5682.txt > site/kant/groundwork.json

Sections are 0 (Preface), 1 to 3, and 4 (Concluding Remark). Footnotes are the
blocks that begin with "*"; each is attached to the paragraph whose "*" it answers.
"""
import json, re, sys

HEADS = {"PREFACE": 0, "FIRST SECTION": 1, "SECOND SECTION": 2, "THIRD SECTION": 3, "CONCLUDING REMARK": 4}
TITLE = re.compile(r"(SEC_\d|TRANSITION|OF |TO THE|CRITIQUE|THE END|[A-Z ]+$|The Autonomy of|Heteronomy of|"
                   r"of Morality$|Classification of|founded on the|The Concept of Freedom|Freedom must be|"
                   r"of all Rational|Of the |How is a)")


def parse(path):
    text = open(path, encoding="utf-8").read().replace("\r", "")
    text = text[text.index("\nPREFACE\n"):text.index("*** END")]
    out, section, waiting = [], 0, []
    for block in re.split(r"\n\s*\n", text):
        p = " ".join(block.split())
        if not p:
            continue
        if p.upper() in HEADS:
            section = HEADS[p.upper()]
        elif p.startswith("* "):
            assert waiting, p[:60]
            out[waiting.pop(0)]["notes"].append(p[2:])
        elif len(p) < 90 and TITLE.match(p):
            continue
        else:
            stars = len(re.findall(r" \*(?= |$)", p))
            out.append({"n": len(out) + 1, "section": section, "text": re.sub(r" \*(?= |$)", "", p), "notes": []})
            waiting += [len(out) - 1] * stars
    assert not waiting, waiting
    return out


if __name__ == "__main__":
    json.dump(parse(sys.argv[1]), sys.stdout, ensure_ascii=False, indent=0)
