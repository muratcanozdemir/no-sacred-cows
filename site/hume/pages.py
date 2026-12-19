"""The Hume pages, built by site/build.py into _site/enquiry/ and _site/hume/.

Fails if a quotation is not in the paragraph it is given for, if a paragraph is
neither covered by an argument nor listed as carrying none, if an argument has no
theorem, if a failure or an added premise has no countermodel, or if a premise or
repair is missing.
"""
import json
from collections import Counter
from html import escape

SECTIONS = ["Of the different species of philosophy", "Of the origin of ideas", "Of the association of ideas",
            "Sceptical doubts", "Sceptical solution of these doubts", "Of probability",
            "Of the idea of necessary connexion", "Of liberty and necessity", "Of the reason of animals",
            "Of miracles", "Of a particular providence and of a future state", "Of the sceptical philosophy"]
ACCOUNTS = {"of-ideas": [1, 2, 3], "of-induction": [4, 5, 6, 9], "of-necessity": [7, 8],
            "of-miracles": [10], "of-scepticism": [11, 12]}
REVIEW = ("The division into arguments, the verdicts and the notes are one reading by an AI model (Claude), "
          "not reviewed by a Hume scholar.")
COUNTERMODEL = r"refutes|needs|not_"


def section(cid):
    return int(cid.split("a")[0])


def label(cid):
    return f"§{section(cid)}.{cid.split('a')[1]}"


def order(cid):
    return tuple(map(int, cid.split("a")))


def hume_key(site):
    return site.key().replace("the demonstration", "the argument").replace("the proposition", "the argument")


def build(site, write):
    root, out = site.ROOT, site.OUT
    load = lambda name: json.loads((root / "site" / "hume" / name).read_text(encoding="utf-8"))
    paras = {p["n"]: p for p in load("enquiry.json")}
    claims = {c["id"]: c for c in load("claims.json")}
    verdicts, principles, silent = load("verdicts.json"), load("principles.json"), load("no_argument.json")
    premises, repairs, findings = load("premises.json"), load("repairs.json"), load("findings.json")
    thms = site.theorems("Hume")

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
    accounts(root, verdicts, premises, repairs, write)

    cited_by = {}
    for cid, c in claims.items():
        for u in c["uses"]:
            cited_by.setdefault(u, []).append(cid)
    name = lambda node: label(node) if node in claims else principles[node][0]
    foot = ('<span>Text: Hume’s <cite>Enquiry</cite> (public domain), Project Gutenberg 9662</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Hume/literature.md">What was read</a>')

    def nav(up):
        return (f'<a href="{up}enquiry/">Map of the <cite>Enquiry</cite></a> <a href="{up}enquiry/verdicts.html">Verdicts</a> '
                f'<a href="{up}hume/premises.html">Premises</a> <a href="{up}hume/">Explorer</a> '
                f'<a href="{up}ethics/">Spinoza</a> <a href="{site.REPO}">Source</a>')

    def page(title, body, script=""):
        return site.page(title, body, 1, script, nav=nav("../"), foot=foot)

    def url(t):
        return f'{site.REPO}/blob/{site.SHA}/{thms[t]["file"]}#L{thms[t]["line"]}'

    def source(t):
        return f' <a href="{url(t)}"><code>{escape(t)}</code></a>' if t else ""

    (out / "enquiry").mkdir(parents=True, exist_ok=True)
    (out / "hume").mkdir(parents=True, exist_ok=True)

    ids = sorted(claims, key=order)
    for i, cid in enumerate(ids):
        c, v = claims[cid], verdicts[cid]
        pager = " ".join(f'<a href="{ids[j]}.html">{w} {label(ids[j])}</a>'
                         for j, w in ((i - 1, "←"), (i + 1, "→")) if 0 <= j < len(ids))
        extra = ""
        for f in premises:
            if cid in f["props"]:
                extra += (f'<p><b>Premise added:</b> {escape(f["premise"])} <a href="../hume/premises.html">{escape(f["title"])}</a></p>'
                          f'<p><b>Source:</b> {escape(f["source"])}</p>')
        for r in repairs:
            if r["prop"] == cid:
                extra += f'<p><b>{site.OUTCOMES[r["outcome"]]}:</b> {escape(r["text"])}{source(r["thm"])}</p>'
        link = lambda node: f'<a href="{node}.html">{label(node)}</a>' if node in claims else f"<span>{escape(name(node))}</span>"
        text = "".join(
            f'<p><b>¶{n}</b> {escape(paras[n]["text"])}</p>' + "".join(f'<p><small>Hume’s note: {escape(t)}</small></p>' for t in paras[n]["notes"])
            for n in c["paras"])
        main_thm = thms[v["thm"][0]]
        hyps = "".join(f"<li><code>{escape(' '.join(h.split()))}</code></li>" for h in main_thm["hyps"])
        blocks = "".join(f'<h3><a href="{url(t)}"><code>{escape(t)}</code></a></h3><pre><code>{escape(thms[t]["source"])}</code></pre>'
                         for t in v["thm"])
        body = f"""<p class="pager">{pager}</p>
<div class="prose">
<h1>{label(cid)}</h1>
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
<div class="prose"><h2>The text</h2>{text}<p>{REVIEW}</p></div>"""
        (out / "enquiry" / f"{cid}.html").write_text(page(f"Enquiry {label(cid)}", body), encoding="utf-8")

    pre = "".join(f'<button type="button" class="node premise" data-id="{k}" style="width:auto;padding-inline:.4rem">{escape(n)}</button>'
                  for k, (n, _) in principles.items())
    columns = []
    for k, title in enumerate(SECTIONS, 1):
        cells = "".join(
            f'<button type="button" class="node v-{verdicts[i]["v"]}" data-id="{i}" title="{escape(claims[i]["claim"])}">{i.split("a")[1]}<small>{site.VERDICTS[verdicts[i]["v"]][0]}</small></button>'
            for i in ids if section(i) == k)
        columns.append(f'<section><h2>§{k}. {title}</h2><div class="grid">{cells}</div></section>')
    graph = {node: {"label": name(node), "cites": claims[node]["uses"] if node in claims else [],
                    "href": f"{node}.html" if node in claims else ""} for node in [*claims, *principles]}
    body = f"""<h1>Map of the <cite>Enquiry</cite></h1>
<p class="prose">Choose an argument or a principle to see what rests on it. Hume does not number his arguments or cite them, so both the division and the links were made by hand.</p>
{hume_key(site)}
<p class="prose">{REVIEW}</p>
<div id="panel" class="sheet" role="status" data-noun="arguments">Nothing chosen.</div>
<h2>Principles</h2>
<div class="grid">{pre}</div>
<div class="map">{"".join(columns)}</div>"""
    script = f'<script type="application/json" id="graph">{json.dumps(graph)}</script>\n<script src="../map.js"></script>'
    (out / "enquiry" / "index.html").write_text(page("Map of the Enquiry", body, script), encoding="utf-8")

    counts = Counter((section(c), v["v"]) for c, v in verdicts.items())
    total = Counter(v["v"] for v in verdicts.values())
    rows = "".join(f"<tr><th>§{k}. {t}</th>" + "".join(f"<td>{counts[(k, v)]}</td>" for v in site.VERDICTS) + "</tr>"
                   for k, t in enumerate(SECTIONS, 1))
    lists = ""
    for status, title, meaning in site.STATUSES:
        items = "".join(f'<li><a href="{f["prop"]}.html">{label(f["prop"])}</a>: {escape(f["title"])}. {escape(f["note"])}</li>'
                        for f in sorted(findings, key=lambda f: order(f["prop"])) if f["status"] == status)
        if items:
            lists += f"<h2>{title}</h2><p>{meaning.replace('Spinoza', 'Hume')}</p><ul>{items}</ul>"
    body = f"""<h1>Hume, taken apart.</h1>
<p class="lead"><cite>An Enquiry concerning Human Understanding</cite> written in Lean, to find what its arguments have to assume. {len(claims)} arguments from all twelve sections, each with a verdict.</p>
<div class="scroll"><table><thead><tr><th>Section</th>{"".join(f"<th>{d[1]}</th>" for d in site.VERDICTS.values())}</tr></thead>
<tbody>{rows}<tr><th>All</th>{"".join(f"<td>{total[v]}</td>" for v in site.VERDICTS)}</tr></tbody></table></div>
{hume_key(site)}
<p class="prose">{REVIEW}</p>
<div class="prose">{lists}</div>"""
    (out / "enquiry" / "verdicts.html").write_text(page("Hume: verdicts", body), encoding="utf-8")

    where = lambda f: ", ".join(f'<a href="../enquiry/{p}.html">{label(p)}</a>' for p in f["props"])
    index = "".join(f'<tr><th><a href="#f{i}">{escape(f["title"])}</a></th><td>{len(f["props"])}</td><td>{escape(f["source"])}</td></tr>'
                    for i, f in enumerate(premises))
    fams = "".join(f'<h2 id="f{i}">{escape(f["title"])}</h2><p class="lead">{escape(f["premise"])}</p><p><b>Used in:</b> {where(f)}</p>'
                   f'<p><b>Source:</b> {escape(f["source"])}</p><p><b>Cost or limit:</b> {escape(f["cost"])}</p><p><b>Lean:</b>{source(f["thm"])}</p>'
                   for i, f in enumerate(premises))
    fixes = "".join(f'<li><a href="../enquiry/{r["prop"]}.html">{label(r["prop"])}</a>, {site.OUTCOMES[r["outcome"]].lower()}: {escape(r["text"])}{source(r["thm"])}</li>'
                    for r in repairs)
    body = f"""<h1>Premises and repairs</h1>
<div class="prose">
<p>What had to be added, gathered into {len(premises)} premises, with the nearest source found in Hume’s intellectual surroundings. None has been shown to be the weakest that would do. “Related” means the source says something nearby, not the premise itself.</p>
<div class="scroll"><table><thead><tr><th>Premise</th><th>Arguments</th><th>Source</th></tr></thead><tbody>{index}</tbody></table></div>
<h2 id="fails">Where the argument fails as written</h2>
<ul>{fixes}</ul>
{fams}
</div>"""
    (out / "hume" / "premises.html").write_text(page("Hume: premises and repairs", body), encoding="utf-8")
    print(f"Hume: {len(claims)} arguments, {len(thms)} theorems, {dict(total)}")


MARK = "<!-- Generated by `python3 site/build.py --accounts`; edit site/hume/*.json instead. -->"


def accounts(root, verdicts, premises, repairs, write):
    """The verdicts, premises and repairs of each group of sections, for its account."""
    cell = lambda text: text.replace("|", "\\|")
    outcomes = {"resolved": "Resolved by a charitable reading", "costly": "Resolved at a cost", "unresolved": "Not resolved"}
    for fname, sections in ACCOUNTS.items():
        ids = sorted((c for c in verdicts if section(c) in sections), key=order)
        table = "".join(
            f'| {label(c)} | {verdicts[c]["v"]} | {cell(verdicts[c]["note"])} | {", ".join(f"`{t}`" for t in verdicts[c]["thm"])} |\n'
            for c in ids)
        rows = ""
        for c in ids:
            rows += "".join(f'| {label(c)} | {cell(outcomes[r["outcome"]] + ". " + r["text"])} | {cell(r["source"])} |\n'
                            for r in repairs if r["prop"] == c)
            rows += "".join(f'| {label(c)} | {cell(f["premise"])} | {cell(f["source"])} |\n' for f in premises if c in f["props"])
        generated = (f"{MARK}\n\n## Every argument\n\n| § | Verdict | Note | Theorems |\n|---|---|---|---|\n{table}\n"
                     "## Premises, repairs and sources\n\nWhat was read for each source is in `literature.md`.\n\n"
                     f"| § | Premise added, or repair | Source |\n|---|---|---|\n{rows}")
        path = root / "Hume" / f"{fname}.md"
        old = path.read_text(encoding="utf-8")
        new = old.split(MARK)[0].rstrip("\n") + "\n\n" + generated
        if write:
            path.write_text(new, encoding="utf-8")
        else:
            assert old == new, f"{path.name} is stale: run python3 site/build.py --accounts"
