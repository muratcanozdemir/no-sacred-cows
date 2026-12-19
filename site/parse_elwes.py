"""One-off: Project Gutenberg 3800 (Elwes, public domain) to ethics.json.

    python3 site/parse_elwes.py path/to/pg3800.txt > site/ethics.json
"""
import json, re, sys

COUNTS = [36, 49, 59, 73, 42]
VALUE = {"i": 1, "v": 5, "x": 10, "l": 50}


def number(roman):
    r = roman.lower()
    return sum(-VALUE[c] if i + 1 < len(r) and VALUE[r[i + 1]] > VALUE[c] else VALUE[c]
               for i, c in enumerate(r))


def citations(text, part, n):
    """Nodes a demonstration cites: 3p7 proposition, 1a4 axiom, 2d2 definition,
    3e30 definition of an emotion. Automatic, so it can miss some."""
    found = set()
    kinds = {None: "p", "Prop": "p", "Def": "d", "Deff": "d", "Ax": "a"}

    def emotions(m):
        for r in re.findall(r"\b[ivxl]+\b", m.group(1)):
            found.add(f"3e{number(r)}")
        return " "
    t = re.sub(r"Def(?:\.|inition)? of (?:the )?Emotions[,.]?((?:[ ,.]*\b(?:and )?[ivxl]+\b)*)", emotions, text)

    def prefixed(m):
        found.add(f"{number(m.group(1))}{kinds[m.group(2)]}{number(m.group(3))}")
        return " "
    t = re.sub(r"\b(IV|V|I{1,3})\.,? (?:(Prop|Deff|Def|Ax)\.?,? ?)?([ivxl]+)\b", prefixed, t)

    for kind, r in re.findall(r"\b(Prop|Deff|Def|Ax)\.,? ([ivxl]+)\b", t):
        found.add(f"{part}{kinds[kind]}{number(r)}")
    if n > 1 and re.search(r"\b(last|foregoing|preceding) Prop", t):
        found.add(f"{part}p{n - 1}")
    found.discard(f"{part}p{n}")
    return sorted(found)


def parse(path):
    raw = open(path, encoding="utf-8").read().replace("\r", "")
    heads = list(re.finditer(r"^PROP\.\s+([IVXL]+)\.", raw, re.M))
    out, part, expected = [], 1, 1
    for i, m in enumerate(heads):
        n = number(m.group(1))
        if part <= 5 and expected > COUNTS[part - 1]:
            part, expected = part + 1, 1
        if part > 5 or n != expected:
            continue
        expected += 1
        end = heads[i + 1].start() if i + 1 < len(heads) else raw.find("*** END", m.start())
        block = raw[m.end():end]
        block = re.split(r"^\s*(?:APPENDIX|PART [IVX]+|Part [IVX]+|DEFINITIONS|DEFINITION OF|AXIOMS?|PREFACE|POSTULATES|LEMMA|N\.B\.)", block, flags=re.M)[0]
        paras = [re.sub(r"\s+", " ", p).strip().replace("--", "—") for p in re.split(r"\n\s*\n", block) if p.strip()]
        statement, rest = paras[0], paras[1:]
        proof = []
        for p in rest:
            if re.match(r"(Note|Explanation)\b", p):
                break
            proof.append(p)
        text = " ".join(proof).replace("—", "--")
        out.append({"id": f"{part}p{n}", "statement": statement, "proof": proof,
                    "cites": citations(text, part, n)})
    got = [sum(o["id"].startswith(f"{p}p") for o in out) for p in range(1, 6)]
    assert got == COUNTS, got
    return out


if __name__ == "__main__":
    json.dump(parse(sys.argv[1]), sys.stdout, ensure_ascii=False, indent=0)
