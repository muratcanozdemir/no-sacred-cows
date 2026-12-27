"""Build the site into _site/ from the Lean sources, site/*.json and docs/.

    python3 site/build.py

Fails if a proposition has no verdict or no theorem, or a named theorem is gone.
"""
import json, os, re, shutil, subprocess, sys
from collections import Counter
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "_site"
REPO = "https://github.com/muratcanozdemir/no-sacred-cows"
SHA = os.environ.get("GITHUB_SHA", "main")
PARTS = ["Of God", "Of the mind", "Of the emotions", "Of human bondage", "Of human freedom"]
ROMAN = ["I", "II", "III", "IV", "V"]
VERDICTS = {
    "follows": ("F", "Follows", "The whole conclusion follows from steps the demonstration gives, none of which is the conclusion over again. The steps themselves are assumed."),
    "premise": ("P", "Needs a premise", "Something the demonstration does not supply had to be added."),
    "restates": ("R", "Restates", "The hypotheses say nearly what the conclusion says, so the proof checks little."),
    "fails": ("X", "Fails as written", "A countermodel shows a gap in the argument or part of it."),
    "open": ("O", "Not proved", "A theorem bears on the proposition without proving all of it."),
}
STATUSES = [
    ("unfound", "No precedent found", "Weak evidence: the searches were short and the main commentaries were not read."),
    ("unsearched", "Not searched", "The literature has not been looked at for these."),
    ("known", "Already known", "Others made these points first."),
]  # "withdrawn" findings stay in findings.json and are not published
OUTCOMES = {"resolved": "Resolved by a charitable reading", "costly": "Resolved at a cost", "unresolved": "Not resolved"}
REVIEW = ("The verdicts are one reading of the Lean theorems, "
          "not reviewed by a Spinoza scholar.")


def binders(sig):
    """Split `name binders : conclusion` at top level."""
    depth, start, groups = 0, None, []
    for i, c in enumerate(sig):
        if c in "([{⦃":
            if depth == 0:
                start = i
            depth += 1
        elif c in ")]}⦄":
            depth -= 1
            if depth == 0 and c == ")":
                groups.append(sig[start + 1:i])
        elif c == ":" and depth == 0 and sig[i:i + 2] != ":=":
            return groups, sig[i + 1:]
    return groups, ""


def theorems(folder="Spinoza"):
    found = {}
    for path in sorted((ROOT / folder).glob("*.lean")):
        lines, spaces = path.read_text(encoding="utf-8").split("\n"), []
        for i, line in enumerate(lines):
            if m := re.match(r"namespace (\S+)", line):
                spaces.append(m[1])
            elif (m := re.match(r"end (\S+)", line)) and spaces and spaces[-1] == m[1]:
                spaces.pop()
            elif m := re.match(r"theorem (\S+)", line):
                end = i + 1
                while end < len(lines) and lines[end].strip() and not re.match(
                        r"(theorem|def|structure|/-|end|section|namespace|variable|inductive)\b", lines[end]):
                    end += 1
                source = "\n".join(lines[i:end])
                head = source.split(":=")[0]
                groups, conclusion = binders(head[len(m[0]):])
                name = ".".join(spaces + [m[1]]).removeprefix(folder + ".")
                assert name not in found, name
                found[name] = {"source": source, "hyps": groups, "goal": " ".join(conclusion.split()),
                               "file": f"{folder}/{path.name}", "line": i + 1}
    return found


def label(node):
    part, kind, n = re.match(r"(\d)([pade])(\d+)", node).groups()
    kinds = {"p": "P", "a": "A", "d": "D", "e": "Def. of the emotions "}
    return f"{ROMAN[int(part) - 1]}, {kinds[kind]}{n}"


def order(node):
    part, kind, n = re.match(r"(\d)([pade])(\d+)", node).groups()
    return int(part), "dape".index(kind), int(n)


def section_nav(up, slug, name, work, title):
    """The links within one philosopher's subpath; none lead to another's."""
    base = f"{up}{slug}/"
    return (f'<a href="{base}">{name}</a> <a href="{base}{work}/">Map of the <cite>{title}</cite></a> '
            f'<a href="{base}premises.html">Premises</a> <a href="{base}explorer/">Explorer</a> <a href="{REPO}">Source</a>')


def page(title, body, depth=0, script="", nav=None, foot=None):
    """`depth` counts folders below the site root. Spinoza's nav and footer are the default."""
    up = "../" * depth
    nav = nav or section_nav(up, "spinoza", "Spinoza", "ethics", "Ethics")
    foot = foot or ('<span>Text: R. H. M. Elwes’s translation (public domain), Project Gutenberg 3800</span>'
                    f'<a href="{REPO}/blob/{SHA}/Spinoza/literature.md">What was read</a>')
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)}</title>
<script src="https://muratcanozdemir.github.io/theme/v1/bar.js" defer></script>
<link rel="stylesheet" href="{up}site.css">
<link rel="stylesheet" href="{up}pages.css">
</head>
<body>
<header class="wrap top"><a href="{up or './'}"><strong>No sacred cows</strong></a><nav>{nav}</nav></header>
<main class="wrap">
{body}
</main>
<footer class="wrap foot">{foot}</footer>
{script}
</body>
</html>
"""


def badge(v):
    letter, name, _ = VERDICTS[v]
    return f'<span class="badge v-{v}"><b aria-hidden="true">{letter}</b> {name}</span>'


def key():
    return "<dl class='key'>" + "".join(
        f"<dt>{badge(v)}</dt><dd>{escape(d[2])}</dd>" for v, d in VERDICTS.items()) + "</dl>"


ACCOUNTS = ["of-god", "of-mind", "of-affects", "of-bondage", "of-freedom"]
MARK = "<!-- Generated by `python3 site/build.py --accounts`; edit site/*.json instead. -->"


def account_table(part, verdicts, premises, repairs):
    """The premises, repairs and sources of one Part, for its account."""
    cell = lambda text: text.replace("|", "\\|")
    rows = []
    for pid, v in verdicts.items():
        if not pid.startswith(f"{part}p"):
            continue
        n = pid.split("p")[1]
        for r in repairs:
            if r["prop"] == pid:
                rows.append((n, "fails as written", f'{OUTCOMES[r["outcome"]]}. {r["text"]}', r["source"]))
        for f in premises:
            if pid in f["props"]:
                rows.append((n, "needs a premise", f["premise"], f["source"] or "none found in what was read"))
    return (f"{MARK}\n\n## Premises, repairs and sources\n\n"
            "What was read for each source is in `literature.md`.\n\n"
            "| P | Verdict | Premise added, or repair | Source |\n|---|---|---|---|\n"
            + "".join(f"| {' | '.join(map(cell, row))} |\n" for row in rows))


def accounts(verdicts, premises, repairs, write):
    for part, name in enumerate(ACCOUNTS, 1):
        path = ROOT / "Spinoza" / f"{name}.md"
        old = path.read_text(encoding="utf-8")
        new = old.split(MARK)[0].rstrip("\n") + "\n\n" + account_table(part, verdicts, premises, repairs)
        if write:
            path.write_text(new, encoding="utf-8")
        else:
            assert old == new, f"{path.name} is stale: run python3 site/build.py --accounts"


def main():
    load = lambda name: json.loads((ROOT / "site" / name).read_text(encoding="utf-8"))
    props = {p["id"]: p for p in load("ethics.json")}
    verdicts, findings, thms = load("verdicts.json"), load("findings.json"), theorems()
    assert set(props) == set(verdicts), set(props) ^ set(verdicts)
    premises, repairs = load("premises.json"), load("repairs.json")
    # the project's rule: every "needs a premise" is collected, every "fails" is retried
    for verdict, covered in (("premise", [p for f in premises for p in f["props"]]), ("fails", [r["prop"] for r in repairs])):
        wanted = {p for p, v in verdicts.items() if v["v"] == verdict}
        assert set(covered) == wanted and len(covered) == len(wanted), (verdict, set(covered) ^ wanted)
    for entry in premises + repairs:
        assert not entry["thm"] or entry["thm"] in thms, entry["thm"]
    accounts(verdicts, premises, repairs, write="--accounts" in sys.argv)

    mine = {}
    for pid, v in verdicts.items():
        part, n = pid.split("p")
        auto = [t for t in thms if re.fullmatch(rf"E{part}\.p{n}(c\d*)?(_.*)?", t)]
        auto.sort(key=lambda t: t != f"E{part}.p{n}")
        missing = [t for t in v["thm"] if t not in thms]
        assert not missing, (pid, missing)
        mine[pid] = list(dict.fromkeys(v["thm"] + auto))
        assert mine[pid], f"{pid} has no theorem"
        assert v["v"] in VERDICTS, (pid, v["v"])
        if v["v"] == "fails":
            assert any(re.search("refutes|needs|not_|fails|candle|narrow", t) for t in mine[pid]), f"{pid}: no countermodel"
    for f in findings:
        assert f["thm"] in thms and f["prop"] in props, f

    cites = {pid: [c for c in p["cites"] if "p" not in c or c in props] for pid, p in props.items()}
    cited_by = {}
    for pid, cs in cites.items():
        for c in cs:
            cited_by.setdefault(c, []).append(pid)

    if OUT.exists():
        shutil.rmtree(OUT)
    tracked = subprocess.run(["git", "ls-files", "docs"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.split()
    for f in tracked:
        target = OUT / Path(f).relative_to("docs")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / f, target)
    spinoza = OUT / "spinoza"
    (spinoza / "ethics").mkdir(parents=True, exist_ok=True)

    def link(node, up=""):
        return f'<a href="{up}{node}.html">{label(node)}</a>' if node in props else f"<span>{label(node)}</span>"

    def source(name, up=""):
        t = thms[name]
        return f' <a href="{REPO}/blob/{SHA}/{t["file"]}#L{t["line"]}"><code>{escape(name)}</code></a>'

    def extra(pid):
        out = ""
        for f in premises:
            if pid in f["props"]:
                out += f'<p><b>Premise added:</b> {escape(f["premise"])} <a href="../premises.html">{escape(f["title"])}</a></p>'
                out += f'<p><b>Source:</b> {escape(f["source"] or "none found in what was read")}</p>'
        for r in repairs:
            if r["prop"] == pid:
                out += f'<p><b>{OUTCOMES[r["outcome"]]}:</b> {escape(r["text"])}{source(r["thm"])}</p>'
        return out

    fams = ""
    for f in premises:
        where = ", ".join(f'<a href="ethics/{p}.html">{label(p)}</a>' for p in f["props"])
        fams += (f'<h2 id="f{premises.index(f)}">{escape(f["title"])}</h2><p class="lead">{escape(f["premise"])}</p><p><b>Used in:</b> {where}</p>'
                 f'<p><b>Source:</b> {escape(f["source"] or "none found in what was read")}</p>'
                 + (f'<p><b>Cost or limit:</b> {escape(f["cost"])}</p>' if f["cost"] else "")
                 + (f'<p><b>Lean:</b>{source(f["thm"])}</p>' if f["thm"] else ""))
    fixes = "".join(
        f'<li><a href="ethics/{r["prop"]}.html">{label(r["prop"])}</a>, {OUTCOMES[r["outcome"]].lower()}: {escape(r["text"])}{source(r["thm"])}</li>'
        for r in repairs)
    index = "".join(
        f'<tr><th><a href="#f{i}">{escape(f["title"])}</a></th><td>{len(f["props"])}</td><td>{escape(f["source"]) or "none found"}</td></tr>'
        for i, f in enumerate(premises))
    (spinoza / "premises.html").write_text(page("Spinoza: premises and repairs", f"""<h1>Premises and repairs</h1>
<div class="prose">
<p>What had to be added, gathered into {len(premises)} premises, with the nearest source found in Spinoza’s intellectual surroundings. Each is the weakest form found that lets the Lean proof go through; that none weaker would do has not been shown. “Related” means the source says something nearby, not the premise itself.</p>
<div class="scroll"><table><thead><tr><th>Premise</th><th>Propositions</th><th>Source</th></tr></thead><tbody>{index}</tbody></table></div>
<h2 id="fails">Where the argument fails as written</h2>
<ul>{fixes}</ul>
{fams}
</div>""", 1), encoding="utf-8")

    ids = list(props)
    for i, pid in enumerate(ids):
        p, v = props[pid], verdicts[pid]
        part, n = map(int, pid.split("p"))
        nav = " ".join(f'<a href="{ids[j]}.html">{w} {label(ids[j])}</a>'
                       for j, w in ((i - 1, "←"), (i + 1, "→")) if 0 <= j < len(ids))
        main_thm = thms[mine[pid][0]]
        hyps = "".join(f"<li><code>{escape(' '.join(h.split()))}</code></li>" for h in main_thm["hyps"])
        blocks = "".join(
            f'<h3><a href="{REPO}/blob/{SHA}/{thms[t]["file"]}#L{thms[t]["line"]}"><code>{escape(t)}</code></a></h3>'
            f'<pre><code>{escape(thms[t]["source"])}</code></pre>' for t in mine[pid])
        body = f"""<p class="pager">{nav}</p>
<div class="prose">
<h1>{label(pid)}</h1>
<p class="lead">{escape(p["statement"])}</p>
<p>{badge(v["v"])} {escape(v["note"] or VERDICTS[v["v"]][2])}</p>
{extra(pid)}
<h2>Demonstration</h2>
{"".join(f"<p>{escape(x)}</p>" for x in p["proof"]) or "<p>None is given.</p>"}
<p><b>Cites:</b> {", ".join(link(c) for c in sorted(cites[pid], key=order)) or "nothing found"}</p>
<p><b>Cited by:</b> {", ".join(link(c) for c in sorted(cited_by.get(pid, []), key=order)) or "nothing found"}</p>
<p><a href="./#{pid}">Show on the map</a></p>
<h2>What <code>{escape(mine[pid][0])}</code> assumes</h2>
{f"<ul>{hyps}</ul>" if hyps else "<p>It has no hypotheses of its own: it is an example or countermodel, or takes its variables from its section.</p>"}
<p><b>And concludes:</b> <code>{escape(main_thm["goal"])}</code></p>
<h2>Lean</h2>
</div>
{blocks}
<p class="prose">{REVIEW}</p>"""
        (spinoza / "ethics" / f"{pid}.html").write_text(page(f"Ethics {label(pid)}", body, 2), encoding="utf-8")

    columns = []
    for k in range(1, 6):
        premises = sorted((c for c in cited_by if c not in props and c.startswith(str(k))), key=order)
        pre = "".join(f'<button type="button" class="node premise" data-id="{c}">{label(c).split(", ")[1].replace("Def. of the emotions ", "E")}</button>' for c in premises)
        cells = "".join(
            f'<button type="button" class="node v-{verdicts[i]["v"]}" data-id="{i}" title="{label(i)}: {VERDICTS[verdicts[i]["v"]][1]}">{i.split("p")[1]}<small>{VERDICTS[verdicts[i]["v"]][0]}</small></button>'
            for i in ids if i.startswith(f"{k}p"))
        columns.append(f'<section><h2>{ROMAN[k-1]}. {PARTS[k-1]}</h2><h3>Definitions and axioms</h3><div class="grid">{pre}</div><h3>Propositions</h3><div class="grid">{cells}</div></section>')
    graph = {node: {"label": label(node), "cites": cites.get(node, []), "href": f"{node}.html" if node in props else ""}
             for node in set(ids) | set(cited_by)}
    body = f"""<h1>Map of the <cite>Ethics</cite></h1>
<p class="prose">Choose a proposition, definition or axiom to see what rests on it. The links are the citations in Spinoza’s demonstrations, picked out automatically, so some may be missing.</p>
{key()}
<p class="prose">{REVIEW}</p>
<div id="panel" class="sheet" role="status">Nothing chosen.</div>
<div class="map">{"".join(columns)}</div>"""
    script = f'<script type="application/json" id="graph">{json.dumps(graph)}</script>\n<script src="../../map.js"></script>'
    (spinoza / "ethics" / "index.html").write_text(page("Map of the Ethics", body, 2, script), encoding="utf-8")

    counts = Counter((pid.split("p")[0], v["v"]) for pid, v in verdicts.items())
    total = Counter(v["v"] for v in verdicts.values())
    rows = "".join(
        f"<tr><th>{ROMAN[k-1]}. {PARTS[k-1]}</th>" + "".join(f"<td>{counts[(str(k), v)]}</td>" for v in VERDICTS) + "</tr>"
        for k in range(1, 6))
    lists = ""
    for status, title, meaning in STATUSES:
        items = "".join(
            f'<li><a href="ethics/{f["prop"]}.html">{label(f["prop"])}</a>: {escape(f["title"])}. {escape(f["note"])}</li>'
            for f in sorted(findings, key=lambda f: order(f["prop"])) if f["status"] == status)
        if items:
            lists += f"<h2>{title}</h2><p>{meaning}</p><ul>{items}</ul>"
    body = f"""<h1>Spinoza, taken apart.</h1>
<p class="lead">Spinoza’s <cite>Ethics</cite> written in Lean, to find what its demonstrations have to assume. All {len(props)} propositions, each with a verdict.</p>
<div class="scroll"><table><thead><tr><th>Part</th>{"".join(f"<th>{d[1]}</th>" for d in VERDICTS.values())}</tr></thead>
<tbody>{rows}<tr><th>All</th>{"".join(f"<td>{total[v]}</td>" for v in VERDICTS)}</tr></tbody></table></div>
{key()}
<p class="prose">{REVIEW}</p>
<div class="prose">{lists}</div>"""
    (spinoza / "index.html").write_text(page("Spinoza: verdicts", body, 1), encoding="utf-8")
    print(f"{len(props)} propositions, {len(thms)} theorems, {dict(total)}")
    for b in book.BOOKS:
        book.build(sys.modules[__name__], b, write="--accounts" in sys.argv)
    theology.build(sys.modules[__name__])
    consciousness.build(sys.modules[__name__])
    responsibility.build(sys.modules[__name__])
    home()


def home():
    """The front page only points to each philosopher's subpath."""
    body = """<h1>Arguments, taken apart.</h1>
<p class="lead">Philosophical arguments written in Lean, to find what they have to assume.</p>
<div class="prose">
<h2><a href="spinoza/">Spinoza</a></h2>
<p>The <cite>Ethics</cite>, every proposition of all five parts.</p>
<h2><a href="hume/">Hume</a></h2>
<p><cite>An Enquiry concerning Human Understanding</cite>, the arguments of all twelve sections.</p>
<h2><a href="kant/">Kant</a></h2>
<p><cite>Groundwork of the Metaphysics of Morals</cite>, the arguments of all three sections.</p>
<h2><a href="descartes/">Descartes</a></h2>
<p><cite>Meditations on the First Philosophy</cite>, the arguments of all six Meditations.</p>
<h2><a href="leibniz/">Leibniz</a></h2>
<p><cite>Monadology</cite>, the arguments of all ninety sections.</p>
<h2><a href="berkeley/">Berkeley</a></h2>
<p><cite>A Treatise Concerning the Principles of Human Knowledge</cite>, the arguments of the Introduction and Part I.</p>
<h2><a href="locke/">Locke</a></h2>
<p><cite>An Essay Concerning Human Understanding</cite>, the chapter on identity and diversity.</p>
</div>
<h1 id="god">Proofs of God</h1>
<p class="lead">Arguments for the existence of God, each on its own pages.</p>
<div class="prose">
<h2><a href="anselm/">Anselm</a></h2>
<p>The argument from that than which nothing greater can be conceived, with Gaunilo’s island.</p>
<h2><a href="avicenna/">Avicenna</a></h2>
<p>The proof that the totality of possible things needs a necessary cause.</p>
<h2><a href="aquinas/">Aquinas</a></h2>
<p>The Five Ways.</p>
<h2><a href="clarke/">Clarke</a></h2>
<p>From dependent beings to one self-existent being.</p>
<h2><a href="paley/">Paley</a></h2>
<p>From the watch to the contriver.</p>
<h2><a href="godel/">Gödel</a></h2>
<p>The ontological proof from positive properties.</p>
<p>Other arguments for God are inside the books above: <a href="descartes/">Descartes</a>, <a href="spinoza/">Spinoza</a>, <a href="leibniz/">Leibniz</a> and <a href="berkeley/">Berkeley</a>.</p>
</div>
<h1 id="theology">Comparative theology</h1>
<p class="lead">What Christian traditions say, and condemn in one another.</p>
<div class="prose">
<h2><a href="theology/justification/">Justification</a></h2>
<p>Catholic, Lutheran, Reformed, Orthodox and Wesleyan: do the sixteenth-century condemnations still apply, and where do the traditions part?</p>
<h2><a href="theology/trinity/">The Trinity</a></h2>
<p>Why the Latin church says the Spirit is from the Son and the Greek church does not, and what “is” must mean if each person is God.</p>
<h2><a href="theology/eucharist/">The Eucharist</a></h2>
<p>What “this is my body” says, where the body is, and whether the bread remains: five traditions in their own documents.</p>
<h2><a href="theology/baptism/">Baptism</a></h2>
<p>What baptism gives, what faith has to do with it, and who may be baptized: four traditions in their own documents.</p>
<h2><a href="theology/predestination/">Predestination and free will</a></h2>
<p>Foreknowledge, the decree, election and the freedom of the will: four traditions in their own documents.</p>
<h2><a href="theology/fragmentation/">Why the traditions divide</a></h2>
<p>How few independent premises account for every split in the five doctrines, and the order the traditions fall in.</p>
</div>
<h1 id="mind">Open questions</h1>
<p class="lead">Questions still in dispute, taken premise by premise.</p>
<div class="prose">
<h2><a href="consciousness/">Consciousness and moral status</a></h2>
<p>What follows about animals, patients and machines from each theory of consciousness and each moral principle.</p>
<h2><a href="responsibility/">Responsibility</a></h2>
<p>Who can be blamed: many hands, the legal tests of capacity, two regresses, and whether the blamable are always owed something.</p>
</div>"""
    foot = '<span>Verdicts not reviewed by a scholar of any of these philosophers</span>'
    (OUT / "index.html").write_text(page("No sacred cows", body, nav=f'<a href="{REPO}">Source</a>', foot=foot), encoding="utf-8")


if __name__ == "__main__":
    import book
    import theology
    import consciousness
    import responsibility
    main()
