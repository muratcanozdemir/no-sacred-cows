"""One-off: John Veitch's translation of the Meditations (public domain), in the
Standard Ebooks edition, to meditations.json.

    python3 -I site/descartes/parse_veitch.py path/to/meditations.xhtml > site/descartes/meditations.json

The page is https://standardebooks.org/ebooks/rene-descartes/philosophical-works/john-veitch/text/meditations-on-the-first-philosophy
Only the six Meditations are kept; sections are their numbers. Note numbers are
dropped.
"""
import json, re, sys
from html import unescape


def parse(path):
    text = open(path, encoding="utf-8").read()
    out = []
    for k in range(1, 7):
        start = text.index(f'<section id="meditations-on-the-first-philosophy-{k}"')
        block = text[start:text.index("</section>", start)]
        for m in re.finditer(r"<p>(.*?)</p>", block, re.S):
            p = re.sub(r"<a [^>]*noteref[^>]*>.*?</a>", "", m[1], flags=re.S)
            p = " ".join(unescape(re.sub(r"<[^>]+>", "", p)).replace("\u2060", "").split())
            out.append({"n": len(out) + 1, "section": k, "text": p, "notes": []})
    return out


if __name__ == "__main__":
    json.dump(parse(sys.argv[1]), sys.stdout, ensure_ascii=False, indent=0)
