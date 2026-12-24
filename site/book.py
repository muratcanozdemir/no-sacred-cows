"""The pages of a book divided by hand into arguments, built by site/build.py
into _site/<slug>/.

Fails if a quotation is not in the paragraph it is given for, if a paragraph is
neither covered by an argument nor listed as carrying none, if an argument has no
theorem, if a failure or an added premise has no countermodel, or if a premise or
repair is missing.
"""
import json
from collections import Counter
from html import escape

# a countermodel is a theorem named for what it shows
COUNTERMODEL = r"refutes|needs|not_"

# `sections` gives each section's number as printed and its title
BOOKS = [
    {"slug": "hume", "folder": "Hume", "name": "Hume", "work": "enquiry", "short": "Enquiry",
     "title": "An Enquiry concerning Human Understanding", "text": "Project Gutenberg 9662", "translator": "", "extent": "all twelve sections",
     "sections": {k: (f"§{k}", t) for k, t in enumerate([
         "Of the different species of philosophy", "Of the origin of ideas", "Of the association of ideas",
         "Sceptical doubts", "Sceptical solution of these doubts", "Of probability",
         "Of the idea of necessary connexion", "Of liberty and necessity", "Of the reason of animals",
         "Of miracles", "Of a particular providence and of a future state", "Of the sceptical philosophy"], 1)},
     "accounts": {"of-ideas": [1, 2, 3], "of-induction": [4, 5, 6, 9], "of-necessity": [7, 8],
                  "of-miracles": [10], "of-scepticism": [11, 12]}},
    {"slug": "kant", "folder": "Kant", "name": "Kant", "work": "groundwork", "short": "Groundwork",
     "title": "Groundwork of the Metaphysics of Morals", "text": "Project Gutenberg 5682", "translator": "tr. T. K. Abbott", "extent": "all three sections",
     "sections": {0: ("Preface", "Preface"), 1: ("I", "From common to philosophical knowledge of morality"),
                  2: ("II", "From popular philosophy to a metaphysic of morals"),
                  3: ("III", "To the critique of pure practical reason"), 4: ("Conclusion", "Concluding remark")},
     "accounts": {"of-the-good-will": [0, 1], "of-the-imperative": [2], "of-freedom": [3, 4]}},
    {"slug": "descartes", "folder": "Descartes", "name": "Descartes", "work": "meditations", "short": "Meditations",
     "title": "Meditations on the First Philosophy", "text": "Standard Ebooks", "translator": "tr. John Veitch", "extent": "all six Meditations",
     "sections": {1: ("I", "Of the things of which we may doubt"), 2: ("II", "Of the nature of the human mind"),
                  3: ("III", "Of God: that He exists"), 4: ("IV", "Of truth and error"),
                  5: ("V", "Of the essence of material things, and again of God"),
                  6: ("VI", "Of material things, and the real distinction of mind and body"),
                  7: ("Obj. V", "Gassendi on the fifth Meditation")},
     "accounts": {"of-doubt": [1, 2], "of-god": [3, 4, 5, 7], "of-body": [6]}},
    {"slug": "leibniz", "folder": "Leibniz", "name": "Leibniz", "work": "monadology", "short": "Monadology",
     "title": "Monadology", "text": "from a transcription", "translator": "tr. Robert Latta", "extent": "all ninety sections",
     "sections": {1: ("I", "Simple substances, §1–18"), 2: ("II", "Souls and minds, §19–30"),
                  3: ("III", "The two principles and God, §31–48"), 4: ("IV", "The world God chose, §49–60"),
                  5: ("V", "Bodies and living things, §61–82"), 6: ("VI", "The city of God, §83–90"),
                  7: ("Origin", "On the ultimate origination of things")},
     "accounts": {"of-substances": [1, 2], "of-god": [3], "of-the-world": [4, 5, 6, 7]}},
    {"slug": "berkeley", "folder": "Berkeley", "name": "Berkeley", "work": "treatise", "short": "Principles",
     "title": "A Treatise Concerning the Principles of Human Knowledge", "text": "Project Gutenberg 4723", "translator": "", "extent": "the Introduction and all 156 sections of Part I",
     "sections": {0: ("Intro", "Introduction: abstract ideas and language"), 1: ("I", "The principles, §1–33"), 2: ("II", "Objections and replies, §34–84"),
                  3: ("III", "Consequences, §85–100"), 4: ("IV", "Natural philosophy and mathematics, §101–134"),
                  5: ("V", "Spirits and God, §135–156"), 6: ("Dial. I", "From the Three Dialogues: heat and pain")},
     "accounts": {"of-abstraction": [0], "of-principles": [1, 6], "of-objections": [2], "of-nature": [3, 4], "of-spirits": [5]}},
    {"slug": "locke", "folder": "Locke", "name": "Locke", "work": "essay", "short": "Essay",
     "title": "An Essay Concerning Human Understanding, II.xxvii, Of Identity and Diversity", "text": "Project Gutenberg 10615", "translator": "", "extent": "all 31 sections of the chapter",
     "sections": {1: ("I", "Things and lives, §1–10"), 2: ("II", "Persons and consciousness, §11–16"),
                  3: ("III", "The cases, §17–27"), 4: ("IV", "A forensic term, §28–31")},
     "accounts": {"of-things": [1], "of-persons": [2, 3, 4]}},
    {"slug": "anselm", "folder": "Anselm", "name": "Anselm", "work": "proslogion", "short": "Proslogion", "proof": True,
     "title": "Proslogion II to IV and V to XI, with Gaunilo and the reply", "text": "the 1903 edition", "translator": "tr. S. N. Deane", "extent": "selected passages of the Proslogion, of Gaunilo and of Anselm’s reply",
     "sections": {1: ("II", "That God exists"), 2: ("III–IV", "That God cannot be conceived not to exist"),
                  3: ("Gaunilo", "On behalf of the fool"), 4: ("Reply", "Anselm’s answer"),
                  5: ("V–XI", "What God is")},
     "accounts": {"of-the-argument": [1, 2, 3, 4, 5]}},
    {"slug": "avicenna", "folder": "Avicenna", "name": "Avicenna", "work": "najat", "short": "proof", "proof": True,
     "title": "The proof of the Necessary Existent", "text": "quoted briefly", "translator": "tr. McGinnis and Reisman, Inati, Hourani",
     "foot": "<span>Short quotations: <cite>Najāt</cite> tr. McGinnis and Reisman, <cite>Ishārāt</cite> tr. Inati, <cite>ʿArshiyya</cite> tr. Hourani</span>",
     "extent": "selected passages of four works, the last as quoted by Adamson",
     "sections": {1: ("Najāt", "The totality of possible things"), 2: ("Ishārāt", "The chain"), 3: ("ʿArshiyya", "The short version"), 4: ("Nature", "Necessity and unity"), 5: ("Attributes", "From the necessary existent to God")},
     "accounts": {"of-the-argument": [1, 2, 3, 4, 5]}},
    {"slug": "aquinas", "folder": "Aquinas", "name": "Aquinas", "work": "summa", "short": "Summa", "proof": True,
     "title": "Summa Theologiae I, question 2, article 3: the Five Ways, with I.46, Contra Gentiles I.13 and De ente c. 4", "text": "Project Gutenberg 17611, New Advent, isidore.co and Fordham", "translator": "tr. Fathers of the English Dominican Province; De ente tr. R. T. Miller", "extent": "the body of the article and selected passages of three other works",
     "sections": {1: ("I", "From motion"), 2: ("II", "From efficient causes"), 3: ("III", "From possibility and necessity"),
                  4: ("IV", "From degrees"), 5: ("V", "From the governance of things"),
                  6: ("Regress", "Without end: per se, per accidens, and the Contra Gentiles"),
                  7: ("Being", "De ente et essentia, chapter 4")},
     "accounts": {"of-the-ways": [1, 2, 3, 4, 5, 6, 7]}},
    {"slug": "clarke", "folder": "Clarke", "name": "Clarke", "work": "demonstration", "short": "Demonstration", "proof": True,
     "title": "A Demonstration of the Being and Attributes of God", "text": "an early nineteenth-century printing", "translator": "", "extent": "propositions I to III and V to X and XII",
     "sections": {1: ("I", "Something from eternity"), 2: ("II", "An independent being"), 3: ("III", "Self-existence"), 4: ("V", "Eternity"),
                  5: ("VI", "Infinity"), 6: ("VII", "Unity"), 7: ("VIII", "Intelligence"), 8: ("IX", "Liberty"), 9: ("X", "Foreknowledge"), 10: ("XII", "Moral necessity")},
     "accounts": {"of-the-argument": [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]}},
    {"slug": "paley", "folder": "Paley", "name": "Paley", "work": "theology", "short": "Natural Theology", "proof": True,
     "title": "Natural Theology, chapters I to III, VI and XXII to XXVI", "text": "an early nineteenth-century printing", "translator": "", "extent": "selected passages of eleven chapters",
     "sections": {1: ("I", "The watch"), 2: ("II", "The watch that makes watches"), 3: ("III", "The application"),
                  4: ("VI", "The argument cumulative"), 5: ("XXII", "Astronomy"), 6: ("XXIII–XXV", "Personality, laws and unity"),
                  7: ("XXVI", "Goodness")},
     "accounts": {"of-the-argument": [1, 2, 3, 4, 5, 6, 7]}},
    {"slug": "godel", "folder": "Godel", "name": "Gödel", "work": "ontological", "short": "Ontological proof", "proof": True,
     "title": "The ontological proof of 1970, with Scott’s version", "text": "", "translator": "", "extent": "the axioms and theorems",
     "foot": "<span>The axioms are stated in our words after Scott’s version; the notes are quoted from Kanckos and Lethen</span>",
     "sections": {1: ("A", "The axioms"), 2: ("T", "What follows"), 3: ("C", "Collapse"), 4: ("Notes", "Gödel on Anselm and Hartshorne")},
     "accounts": {"of-the-argument": [1, 2, 3, 4]}},
]


def section(cid):
    return int(cid.split("a")[0])


def order(cid):
    return tuple(map(int, cid.split("a")))


def label(book, cid):
    return f"{book['sections'][section(cid)][0]}.{cid.split('a')[1]}"


def heading(book, k):
    mark, title = book["sections"][k]
    return title if mark in ("Preface", "Conclusion") else f"{mark}. {title}"


def key_for(site):
    return site.key().replace("the demonstration", "the argument").replace("the proposition", "the argument")


def build(site, book, write):
    root, out = site.ROOT, site.OUT
    slug, who, work, short, folder = (book[k] for k in ("slug", "name", "work", "short", "folder"))
    review = f"The division into arguments, the verdicts and the notes are one reading, not reviewed by a {who} scholar."
    named = lambda cid: label(book, cid)
    load = lambda name: json.loads((root / "site" / slug / name).read_text(encoding="utf-8"))
    paras = {p["n"]: p for p in load(f"{work}.json")}
    claims = {c["id"]: c for c in load("claims.json")}
    verdicts, principles, silent = load("verdicts.json"), load("principles.json"), load("no_argument.json")
    premises, repairs, findings = load("premises.json"), load("repairs.json"), load("findings.json")
    thms = site.theorems(folder)

    assert set(claims) == set(verdicts), set(claims) ^ set(verdicts)
    covered = {n for c in claims.values() for n in c["paras"]} | {int(n) for n in silent}
    assert covered == set(paras), set(paras) ^ covered
    for cid, c in claims.items():
        texts = [t for n in c["paras"] for t in [paras[n]["text"], *paras[n]["notes"]]]
        assert any(c["quote"] in t for t in texts), (cid, "quotation not found", c["quote"])
        assert all(paras[n]["section"] == section(cid) for n in c["paras"]), (cid, "paragraph outside its section")
        assert all(u in claims or u in principles for u in c["uses"]), (cid, c["uses"])
        v = verdicts[cid]
        assert v["v"] in site.VERDICTS and v["thm"], cid
        assert all(t in thms for t in v["thm"]), (cid, [t for t in v["thm"] if t not in thms])
        # both a failure and an added premise must be shown by a countermodel
        if v["v"] in ("fails", "premise"):
            assert any(site.re.search(COUNTERMODEL, t) for t in v["thm"]), f"{cid}: no countermodel"
    for verdict, ids in (("premise", [p for f in premises for p in f["props"]]), ("fails", [r["prop"] for r in repairs])):
        wanted = {c for c, v in verdicts.items() if v["v"] == verdict}
        assert set(ids) == wanted and len(ids) == len(wanted), (verdict, set(ids) ^ wanted)
    for entry in premises + repairs + findings:
        assert not entry["thm"] or entry["thm"] in thms, entry["thm"]
    accounts(root, book, verdicts, premises, repairs, write)

    cited_by = {}
    for cid, c in claims.items():
        for u in c["uses"]:
            cited_by.setdefault(u, []).append(cid)
    name = lambda node: named(node) if node in claims else principles[node][0]
    by = f", {book['translator']}," if book["translator"] else ""
    stated = book.get("foot") or f'<span>Text: {who}’s <cite>{short}</cite>{by} (public domain), {book["text"]}</span>'
    foot = (stated +
            f'<a href="{site.REPO}/blob/{site.SHA}/{folder}/literature.md">What was read</a>')

    def page(title, body, depth, script=""):
        nav = site.section_nav("../" * depth, slug, who, work, short)
        return site.page(title, body, depth, script, nav=nav, foot=foot)

    def url(t):
        return f'{site.REPO}/blob/{site.SHA}/{thms[t]["file"]}#L{thms[t]["line"]}'

    def source(t):
        return f' <a href="{url(t)}"><code>{escape(t)}</code></a>' if t else ""

    home = out / slug
    (home / work).mkdir(parents=True, exist_ok=True)

    ids = sorted(claims, key=order)
    for i, cid in enumerate(ids):
        c, v = claims[cid], verdicts[cid]
        pager = " ".join(f'<a href="{ids[j]}.html">{w} {named(ids[j])}</a>'
                         for j, w in ((i - 1, "←"), (i + 1, "→")) if 0 <= j < len(ids))
        extra = ""
        for f in premises:
            if cid in f["props"]:
                extra += (f'<p><b>Premise added:</b> {escape(f["premise"])} <a href="../premises.html">{escape(f["title"])}</a></p>'
                          f'<p><b>Source:</b> {escape(f["source"])}</p>')
        for r in repairs:
            if r["prop"] == cid:
                extra += f'<p><b>{site.OUTCOMES[r["outcome"]]}:</b> {escape(r["text"])}{source(r["thm"])}</p>'
        link = lambda node: f'<a href="{node}.html">{named(node)}</a>' if node in claims else f"<span>{escape(name(node))}</span>"
        mark = "" if book.get("proof") else "¶"
        text = "".join(
            f'<p><b>{mark}{paras[n].get("label", n)}</b> {escape(paras[n]["text"])}</p>' + "".join(f'<p><small>{who}’s note: {escape(t)}</small></p>' for t in paras[n]["notes"])
            for n in c["paras"])
        main_thm = thms[v["thm"][0]]
        hyps = "".join(f"<li><code>{escape(' '.join(h.split()))}</code></li>" for h in main_thm["hyps"])
        blocks = "".join(f'<h3><a href="{url(t)}"><code>{escape(t)}</code></a></h3><pre><code>{escape(thms[t]["source"])}</code></pre>'
                         for t in v["thm"])
        body = f"""<p class="pager">{pager}</p>
<div class="prose">
<h1>{named(cid)}</h1>
<p class="lead">{escape(c["claim"])}</p>
<blockquote><p>“{escape(c["quote"])}”</p></blockquote>
<p>{site.badge(v["v"])} {escape(v["note"])}</p>
{extra}
<p><b>Rests on:</b> {", ".join(link(u) for u in c["uses"]) or "nothing listed"}</p>
<p><b>Used by:</b> {", ".join(link(u) for u in sorted(cited_by.get(cid, []), key=order)) or "nothing listed"}</p>
<p><a href="./#{cid}">Show on the map</a></p>
<h2>What <code>{escape(v["thm"][0])}</code> assumes</h2>
{f"<ul>{hyps}</ul>" if hyps else "<p>It has no hypotheses of its own: it is an example or countermodel.</p>"}
<p><b>And concludes:</b> <code>{escape(main_thm["goal"])}</code></p>
<h2>Lean</h2>
</div>
{blocks}
<div class="prose"><h2>The text</h2>{text}<p>{review}</p></div>"""
        (home / work / f"{cid}.html").write_text(page(f"{short} {named(cid)}", body, 2), encoding="utf-8")

    pre = "".join(f'<button type="button" class="node premise" data-id="{k}" style="width:auto;padding-inline:.4rem">{escape(n)}</button>'
                  for k, (n, _) in principles.items())
    columns = []
    for k in book["sections"]:
        cells = "".join(
            f'<button type="button" class="node v-{verdicts[i]["v"]}" data-id="{i}" title="{escape(claims[i]["claim"])}">{i.split("a")[1]}<small>{site.VERDICTS[verdicts[i]["v"]][0]}</small></button>'
            for i in ids if section(i) == k)
        columns.append(f'<section><h2>{heading(book, k)}</h2><div class="grid">{cells}</div></section>')
    graph = {node: {"label": name(node), "cites": claims[node]["uses"] if node in claims else [],
                    "href": f"{node}.html" if node in claims else ""} for node in [*claims, *principles]}
    body = f"""<h1>Map of the <cite>{short}</cite></h1>
<p class="prose">Choose an argument or a principle to see what rests on it. {who} does not number his arguments or cite them, so both the division and the links were made by hand.</p>
{key_for(site)}
<p class="prose">{review}</p>
<div id="panel" class="sheet" role="status" data-noun="arguments">Nothing chosen.</div>
<h2>Principles</h2>
<div class="grid">{pre}</div>
<div class="map">{"".join(columns)}</div>"""
    script = f'<script type="application/json" id="graph">{json.dumps(graph)}</script>\n<script src="../../map.js"></script>'
    (home / work / "index.html").write_text(page(f"Map of the {short}", body, 2, script), encoding="utf-8")

    counts = Counter((section(c), v["v"]) for c, v in verdicts.items())
    total = Counter(v["v"] for v in verdicts.values())
    rows = "".join(f"<tr><th>{heading(book, k)}</th>" + "".join(f"<td>{counts[(k, v)]}</td>" for v in site.VERDICTS) + "</tr>"
                   for k in book["sections"])
    lists = ""
    for status, title, meaning in site.STATUSES:
        items = "".join(f'<li><a href="{work}/{f["prop"]}.html">{named(f["prop"])}</a>: {escape(f["title"])}. {escape(f["note"])}</li>'
                        for f in sorted(findings, key=lambda f: order(f["prop"])) if f["status"] == status)
        if items:
            lists += f"<h2>{title}</h2><p>{meaning.replace('Spinoza', who)}</p><ul>{items}</ul>"
    body = f"""<h1>{who}, taken apart.</h1>
<p class="lead"><cite>{book["title"]}</cite> written in Lean, to find what its arguments have to assume. {len(claims)} arguments from {book["extent"]}, each with a verdict.</p>
<div class="scroll"><table><thead><tr><th>Section</th>{"".join(f"<th>{d[1]}</th>" for d in site.VERDICTS.values())}</tr></thead>
<tbody>{rows}<tr><th>All</th>{"".join(f"<td>{total[v]}</td>" for v in site.VERDICTS)}</tr></tbody></table></div>
{key_for(site)}
<p class="prose">{review}</p>
<div class="prose">{lists}</div>"""
    (home / "index.html").write_text(page(f"{who}: verdicts", body, 1), encoding="utf-8")

    where = lambda f: ", ".join(f'<a href="{work}/{p}.html">{named(p)}</a>' for p in f["props"])
    index = "".join(f'<tr><th><a href="#f{i}">{escape(f["title"])}</a></th><td>{len(f["props"])}</td><td>{escape(f["source"])}</td></tr>'
                    for i, f in enumerate(premises))
    fams = "".join(f'<h2 id="f{i}">{escape(f["title"])}</h2><p class="lead">{escape(f["premise"])}</p><p><b>Used in:</b> {where(f)}</p>'
                   f'<p><b>Source:</b> {escape(f["source"])}</p><p><b>Cost or limit:</b> {escape(f["cost"])}</p><p><b>Lean:</b>{source(f["thm"])}</p>'
                   for i, f in enumerate(premises))
    fixes = "".join(f'<li><a href="{work}/{r["prop"]}.html">{named(r["prop"])}</a>, {site.OUTCOMES[r["outcome"]].lower()}: {escape(r["text"])}{source(r["thm"])}</li>'
                    for r in repairs)
    body = f"""<h1>Premises and repairs</h1>
<div class="prose">
<p>What had to be added, gathered into {len(premises)} premises, with the nearest source found in {who}’s intellectual surroundings. None has been shown to be the weakest that would do. “Related” means the source says something nearby, not the premise itself.</p>
<div class="scroll"><table><thead><tr><th>Premise</th><th>Arguments</th><th>Source</th></tr></thead><tbody>{index}</tbody></table></div>
<h2 id="fails">Where the argument fails as written</h2>
<ul>{fixes}</ul>
{fams}
</div>"""
    (home / "premises.html").write_text(page(f"{who}: premises and repairs", body, 1), encoding="utf-8")
    print(f"{who}: {len(claims)} arguments, {len(thms)} theorems, {dict(total)}")


def accounts(root, book, verdicts, premises, repairs, write):
    """The verdicts, premises and repairs of each group of sections, for its account."""
    mark = f"<!-- Generated by `python3 site/build.py --accounts`; edit site/{book['slug']}/*.json instead. -->"
    cell = lambda text: text.replace("|", "\\|")
    outcomes = {"resolved": "Resolved by a charitable reading", "costly": "Resolved at a cost", "unresolved": "Not resolved"}
    for fname, sections in book["accounts"].items():
        ids = sorted((c for c in verdicts if section(c) in sections), key=order)
        table = "".join(
            f'| {label(book, c)} | {verdicts[c]["v"]} | {cell(verdicts[c]["note"])} | {", ".join(f"`{t}`" for t in verdicts[c]["thm"])} |\n'
            for c in ids)
        rows = ""
        for c in ids:
            rows += "".join(f'| {label(book, c)} | {cell(outcomes[r["outcome"]] + ". " + r["text"])} | {cell(r["source"])} |\n'
                            for r in repairs if r["prop"] == c)
            rows += "".join(f'| {label(book, c)} | {cell(f["premise"])} | {cell(f["source"])} |\n' for f in premises if c in f["props"])
        generated = (f"{mark}\n\n## Every argument\n\n| § | Verdict | Note | Theorems |\n|---|---|---|---|\n{table}\n"
                     "## Premises, repairs and sources\n\nWhat was read for each source is in `literature.md`.\n\n"
                     f"| § | Premise added, or repair | Source |\n|---|---|---|\n{rows}")
        path = root / book["folder"] / f"{fname}.md"
        old = path.read_text(encoding="utf-8")
        new = old.split(mark)[0].rstrip("\n") + "\n\n" + generated
        if write:
            path.write_text(new, encoding="utf-8")
        else:
            assert old == new, f"{path.name} is stale: run python3 site/build.py --accounts"
