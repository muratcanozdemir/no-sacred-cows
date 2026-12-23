"""The comparative theology pages, built by site/build.py into _site/theology/.

Fails if a theorem is gone, or does not prove the verdict the page states.
"""
import json
from html import escape

SAID = {"under": ("Falls under", "FallsUnder"), "clear": ("Clear", "ClearOf"), "open": ("Left open", "LeavesOpen")}
DIRECTIONS = [("trent", "Trent’s canons against Lutheran teaching"),
              ("lutheran", "Lutheran rejections against Catholic teaching")]


def build(site):
    build_justification(site)
    build_trinity(site)


def build_trinity(site):
    here = site.ROOT / "site" / "theology" / "trinity"
    rows = json.loads((here / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Trinity")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t
    out = site.OUT / "theology" / "trinity"
    out.mkdir(parents=True, exist_ok=True)
    nav = (f'<a href="../../theology/">Theology</a> <a href="./">The Trinity</a> '
           f'<a href="{site.REPO}">Source</a>')
    foot = ('<span>English texts, listed with what was read. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Trinity/literature.md">What was read</a>')
    tables = ""
    for key, title in (("origin", "Does the Spirit proceed from the Son?"), ("identity", "Can three persons each be the one God?")):
        lines = ""
        for r in (r for r in rows if r["section"] == key):
            links = ""
            for t in r["thms"]:
                x = thms[t]
                url = f"{site.REPO}/blob/{site.SHA}/{x['file']}#L{x['line']}"
                links += (f"<details><summary>Lean</summary><pre><code>{escape(x['source'])}</code></pre>"
                          f'<a href="{url}">{escape(t)}</a></details>')
            lines += (f"<tr><th>{r['premises']}</th><td>{r['result']}</td>"
                      f"<td><strong>{escape(r['verdict'])}</strong>{links}</td></tr>")
        tables += (f"<h2>{title}</h2><div class='scroll'><table><thead><tr><th>Premises</th><th>Result</th>"
                   f"<th>Verdict</th></tr></thead><tbody>{lines}</tbody></table></div>")
    body = f"""<h1>Three persons, one God.</h1>
<p class="lead">Two questions about the Trinity, tried in Lean on the texts of the councils and confessions: why the Latin church says the Spirit is from the Son, and what “is” must mean if each person is the one God.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>The Latin argument is short and rests on one premise.</strong> Aquinas’s <cite>Summa</cite> I q.36 a.2 needs three distinct persons, that distinct persons differ only by opposed relations, and that the Son is not from the Spirit. Nothing said of the Father is used.</li>
<li><strong>The Greek position, as the 1995 Vatican document reports it, denies that premise, and the strong monarchy of the Father contradicts it.</strong> The two cannot both be held of three distinct persons. A weaker monarchy, the Father as ultimate source, fits the Latin model.</li>
<li><strong>If “is” is identity, “each person is the one reality” makes the persons one.</strong> The creedal “is” is therefore not an equivalence relation. The ways out each give up something different: relative identity gives up Leibniz’s law for the relation, and the social reading gives up that each person is the reality.</li>
<li><strong>Lateran IV condemns the social reading only given that “is” is identity.</strong> Without that premise the condemnation is left open.</li>
</ul>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>Lateran IV (Tanner), Florence’s <cite>Cantate Domino</cite>, Aquinas (the English Dominican Fathers), Augustine, the <cite>Augsburg Confession</cite> I, the <cite>Belgic Confession</cite> 8 and 9, and the 1995 Vatican document on the procession of the Spirit, all in English. The <cite>Augsburg Confession</cite> and the <cite>Belgic Confession</cite> state three distinct persons of one essence; the <cite>Belgic Confession</cite> adds that the Spirit proceeds from the Father and the Son, and the <cite>Augsburg Confession</cite> says nothing of the procession. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>That the Latin argument rests on the opposition of relations, and that the creedal “is” cannot be plain identity, are old. The relative-identity solution is Geach’s, and the statement used here is Molto’s. What is added here is that each step is checked.</p>
<h2>Limits</h2>
<ul>
<li>The Greek position is taken from the 1995 Catholic document. No Orthodox text was read, so what Orthodoxy holds is the Catholic account of it.</li>
<li>The Nicene-Constantinopolitan and Athanasian Creeds, the Cappadocian Fathers and the <cite>Formula of Concord</cite> were not read, and no Reformed text beyond the <cite>Belgic Confession</cite>.</li>
<li>The models are of three persons and one reality. They say nothing of the incarnation, or of how the persons act.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("The Trinity", body, 2, "", nav, foot), encoding="utf-8")


def build_justification(site):
    here = site.ROOT / "site" / "theology" / "justification"
    claims = json.loads((here / "claims.json").read_text(encoding="utf-8"))
    thms = site.theorems("Justification")
    for c in claims:
        assert c["thm"] in thms, c["thm"]
        assert thms[c["thm"]]["goal"].startswith(SAID[c["verdict"]][1] + " "), (c["thm"], c["verdict"])

    top = site.OUT / "theology"
    out = top / "justification"
    (out / "explorer").mkdir(parents=True, exist_ok=True)

    def nav(up):
        base = f"{up}theology/justification/"
        return (f'<a href="{up}theology/">Theology</a> <a href="{base}">Justification</a> '
                f'<a href="{base}explorer/">Explorer</a> <a href="{site.REPO}">Source</a>')

    foot = ('<span>Latin and English texts, listed with what was read. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Justification/literature.md">What was read</a>')

    def write(path, title, body, depth, script=""):
        path.write_text(site.page(title, body, depth, script, nav("../" * depth), foot), encoding="utf-8")

    write(top / "index.html", "Comparative theology", """<h1>Doctrines, compared.</h1>
<p class="lead">What Christian traditions say, and condemn in one another, written in Lean.</p>
<div class="prose"><h2><a href="justification/">Justification</a></h2>
<p>Catholic and Lutheran: the Council of Trent, the Lutheran confessions and the Joint Declaration of 1999.</p>
<h2><a href="trinity/">The Trinity</a></h2>
<p>Catholic, Lutheran and Reformed: the filioque, and what “is” means in “each person is God”.</p></div>""", 1)

    tables = ""
    for direction, title in DIRECTIONS:
        lines = ""
        for c in (c for c in claims if c["direction"] == direction):
            t = thms[c["thm"]]
            reading = f"<p><em>Read:</em> {escape(c['reading'])}</p>" if c["reading"] else ""
            url = f"{site.REPO}/blob/{site.SHA}/{t['file']}#L{t['line']}"
            lines += (f"<tr><th>{escape(c['canon'])}<br><small>{escape(c['says'])}</small></th>"
                      f"<td>{escape(c['side'])}{reading}</td><td><strong>{SAID[c['verdict']][0]}</strong>"
                      f"<details><summary>Lean</summary><pre><code>{escape(t['source'])}</code></pre>"
                      f'<a href="{url}">{escape(c["thm"])}</a></details></td></tr>')
        tables += (f"<h2>{title}</h2><div class='scroll'><table><thead><tr><th>Condemns</th><th>Held against</th>"
                   f"<th>Verdict</th></tr></thead><tbody>{lines}</tbody></table></div>")

    write(out / "index.html", "Justification: Catholic and Lutheran", f"""<h1>Do the condemnations still apply?</h1>
<p class="lead">In 1999 the Catholic Church and the Lutheran World Federation declared that the condemnations each had pronounced on justification do not apply to the other’s teaching as their <cite>Joint Declaration</cite> presents it. Here the condemnations and the teachings are written in Lean and tried against each other.</p>
<p><a href="explorer/">Choose the readings yourself</a></p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>One disagreement survives every reading tried, in both directions: what makes a person righteous.</strong> Trent says the one formal cause is the justice by which God makes us just. The <cite>Formula of Concord</cite> says it is not the inherent newness. Each falls under the other’s condemnation, and the two cannot both be held.</li>
<li><strong>For each Lutheran rejection tried against it, the <cite>Declaration</cite> or its <cite>Annex</cite> has a reading that is clear.</strong> Often that is because it does not say: whether renewal is part of righteousness, whether love is a cause, in which sense righteousness is preserved. The rejection about perfectly keeping the law was tried against Trent only.</li>
<li><strong>Most other results turn on one word or one construal.</strong> Which is right is a question of history and exegesis, which Lean does not settle.</li>
<li><strong>The quarrel over sin is symmetrical.</strong> With one sense of “sin” for both sides, exactly one of the two condemnations lands. With each side keeping its own, neither does.</li>
</ul>
<p>A side <strong>falls under</strong> a condemnation if what it says entails what is condemned, is <strong>clear</strong> of it if it entails the denial, and otherwise <strong>leaves it open</strong>.</p>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>Trent was read in Latin, as were the <cite>Augsburg Confession</cite> and, in part, the Epitome of the <cite>Formula</cite>. The <cite>Apology</cite>, the <cite>Smalcald Articles</cite> and the Solid Declaration were read in the English of <a href="https://bookofconcord.org/">bookofconcord.org</a>, the <cite>Joint Declaration</cite> in the <a href="https://ecumenism.net/archive/docu/1999_lwf_pcpcu_joint_declaration_on_justification.php">official English text</a>. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>That some condemnations apply under one reading of a term and not another was said by the participants themselves, and that the formal cause divides Trent from the <cite>Formula</cite> is stated in the <cite>Formula</cite> and pressed by the <cite>Declaration</cite>’s critics. What is added here is that each step is checked.</p>
<h2>Limits</h2>
<ul>
<li>The proofs are short. The work is in how each sentence became a premise.</li>
<li>These are selected condemnations, not all of them. Of assurance of salvation, canons 13 and 16 are tried and 14 and 15 are not.</li>
<li>Declaration §21 is taken to say what the <cite>Formula</cite> says about the will.</li>
<li>The <cite>Apology</cite> and the <cite>Solid Declaration</cite> were read in English only.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>""", 2)

    rows = sorted({c["row"]: c for c in reversed(claims)}.items())
    assert [i for i, _ in rows] == list(range(len(rows)))
    lists = ""
    for direction, title in DIRECTIONS:
        items = "".join(f"<li>{escape(c['side'])}: {escape(c['canon'])}, {escape(c['says'])}. "
                        f"<strong id='v{i}'></strong></li>" for i, c in rows if c["direction"] == direction)
        lists += f"<h2>{title}</h2><ul class='verdict' role='status'>{items}</ul>"
    data = json.dumps([i for i, _ in rows])
    write(out / "explorer" / "index.html", "Justification: choose the readings", f"""<h1>Choose the readings.</h1>
<p class="lead">Each pair is two ways of reading one sentence or word. The verdicts below change with them.</p>
<noscript><p>The explorer needs JavaScript. The <a href="../">table of results</a> does not.</p></noscript>
<div id="choices"></div>
{lists}""", 3, f'<script type="application/json" id="rows">{data}</script>\n<script src="lab.js"></script>')
