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
    build_eucharist(site)
    build_baptism(site)
    build_predestination(site)
    build_fragmentation(site)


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
<p class="lead">Two questions about the Trinity, tried in Lean on the creeds, councils and confessions of the Greek and Latin churches: why the Latin church says the Spirit is from the Son and the Greek church says not, and what “is” must mean if each person is the one God.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>The Latin argument is short and rests on one premise.</strong> Aquinas’s <cite>Summa</cite> I q.36 a.2 needs three distinct persons, that distinct persons differ only by opposed relations, and that the Son is not from the Spirit.</li>
<li><strong>Photios and the <cite>Tomus</cite> of 1285 object with a different premise: one cause for each person.</strong> With the Spirit from the Father it excludes the filioque, and the two premises cannot both be held. Here what is said of the Father is not idle.</li>
<li><strong>The unit of counting causes is the whole disagreement.</strong> Florence counts principles, and calls the Father and the Son one. The <cite>Tomus</cite> counts persons, and condemns “not as two principles” as a plurality of causes. Which unit is right is not settled by the proofs.</li>
<li><strong>If causation passes by the common nature, the Spirit causes itself.</strong> That is the <cite>Tomus</cite>’s own argument, and it holds. The Latin argument does not ground causation in the nature but in the opposition of relations.</li>
<li><strong>If “is” is identity, “each person is the one reality” makes the persons one.</strong> The creedal “is” is not an equivalence relation, and the <cite>Quicumque</cite>’s “and yet not three” needs a count that is not a count of persons.</li>
<li><strong>Lateran IV condemns the social reading only given that “is” is identity.</strong> Without that premise the condemnation is left open.</li>
</ul>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>Greek: the Creed of Constantinople. Latin: the <cite>Quicumque</cite> and the <cite>Augsburg Confession</cite> I. In English: Lateran IV, Florence’s <cite>Cantate Domino</cite>, Aquinas, Augustine, Gregory of Nazianzus, Photios’s <cite>Mystagogy</cite>, the <cite>Tomus</cite> of 1285 (Papadakis’s translation), the Confession of Dositheus, the <cite>Belgic Confession</cite> 8 and 9 and the <cite>Westminster Confession</cite> II.3. The Greek of the Creed is Dossetti’s edition. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>That the sentences cannot all hold if “is” is identity is where the modern discussion starts (H. E. Baber in the <cite>Internet Encyclopedia of Philosophy</cite>; Richard Cartwright), and Peter van Inwagen gave a model in which they are consistent with identity made relative. The Latin argument for the filioque has been formalised before, by Fábio Bertato (2020, seen only in abstract) and by Luis Callén Duque (2026), whose premises are in substance those here and who also finds that what is said of the Father does no work. What is added here is that each step is machine-checked and the premise on which the two sides part is named.</p>
<h2>Limits</h2>
<ul>
<li>Photios, the <cite>Tomus</cite>, Gregory and Dositheus were read in English, and the Greek of the last three was not seen. Photios’s first eighteen paragraphs were not read.</li>
<li>Maximus the Confessor’s letter to Marinus, Palamas, Basil and Anselm on the procession were not read. The Heidelberg Catechism, the Second Helvetic Confession and the <cite>Formula of Concord</cite> on the Trinity were not read.</li>
<li>The models are of three persons and one reality. They say nothing of the incarnation, or of how the persons act.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("The Trinity", body, 2, "", nav, foot), encoding="utf-8")


def build_eucharist(site):
    here = site.ROOT / "site" / "theology" / "eucharist"
    rows = json.loads((here / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Eucharist")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t
    out = site.OUT / "theology" / "eucharist"
    out.mkdir(parents=True, exist_ok=True)
    nav = (f'<a href="../../theology/">Theology</a> <a href="./">The Eucharist</a> '
           f'<a href="{site.REPO}">Source</a>')
    foot = ('<span>English texts, listed with what was read. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Eucharist/literature.md">What was read</a>')
    tables = ""
    for key, title in (("words", "What do “this” and “is” say?"), ("presence", "Where is the body?"),
                       ("conversion", "Does the bread remain?"), ("traditions", "Where the traditions part")):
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
    body = f"""<h1>This is my body.</h1>
<p class="lead">What the councils and confessions of five traditions say about the bread and the wine, tried in Lean: what “this” and “is” must be, how the body can be at the altar and in heaven, and whether the bread remains.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>Five sentences cannot all hold, and each tradition leaves by a different door.</strong> “Is” is identity; the words are true; what they point at is locally on the altar; the body is locally in heaven; a body is locally in one place. Aquinas states the objection himself (<cite>Summa</cite> III q.75 a.1, objection 3).</li>
<li><strong>Lutheran, Zwingli and the Reformed give up identity.</strong> The Lutheran keeps the real presence in a mode that is not local, Zwingli does not.</li>
<li><strong>Catholic and Orthodox give up that the thing pointed at is locally on the altar.</strong> “This” is the body, there after the manner of substance (III.76.5, Trent 13.1). Dositheus says one body is in many places.</li>
<li><strong>With a fixed “this” and “is” as identity, the words could not make the sentence true.</strong> Aquinas lets “this” stand for what is under the species (III.78.5); the Lutheran and the sign readings let “is” be a relation that begins to hold.</li>
<li><strong>The argument that the bread does not remain rests on a disjunction.</strong> A thing begins to be where it was not by moving there or by something's being converted into it (III.75.2). The Epitome of the <cite>Formula of Concord</cite> says God has other modes of being in a place, and that is the premise the Lutheran side denies.</li>
<li><strong>Accidents without a subject need an exception to the common law of nature.</strong> Aquinas says so himself (III.77.1 ad 1). The Lutherans and the Reformed avoid it by keeping the bread.</li>
</ul>
<p><strong>Verdict: needs a premise.</strong> Which door is right is not decided by the proofs. The models say what each door costs.</p>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>Greek: the words of institution. In English: Lateran IV, Trent session 13, Aquinas III q.75–78, the <cite>Augsburg Confession</cite> X, the <cite>Formula of Concord</cite> (Epitome VII, parts of the Solid Declaration), the Marburg Articles, Zwingli's <cite>Account of the Faith</cite>, Calvin's <cite>Institutes</cite> IV.17 (parts), the Belgic, Heidelberg, Westminster and Second Helvetic confessions, the Baptist Confession of 1689, the Confession of Dositheus, the Methodist Articles XVI and XVIII, John of Damascus and Cyril of Jerusalem. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>That the five sentences conflict is Aquinas's own objection, and the Lutheran modes of presence are Luther's, quoted in the Solid Declaration. One body in many places is a standing problem in the recent literature (H. E. Baber; Martin Pickup), and the accounts have been sorted by the mode of presence and whether the bread remains (James Arcadi); Travis Dumsday argues that accidents without a subject rest on a theory of space that may be given up. Most of this was seen only in abstract. What we have not found stated, and add, is that each text's reply to the five sentences is exactly one door, with each step checked.</p>
<h2>Limits</h2>
<ul>
<li>The Latin of Aquinas, Trent and the Lutheran books was not read, nor was the German of Luther. Solid Declaration VIII, on the person of Christ, was not read, and the Lutheran account of the body's presence rests on it.</li>
<li>The Orthodox side is Dositheus and Damascus alone. The Baptist Confession of 1689 has Christ spiritually present to faith, and is not counted as memorialist. The <cite>epiclesis</cite>, the Mass as sacrifice, adoration, and who receives (Aquinas III q.80) were not read.</li>
<li>The models say nothing of the sacrifice, of time beyond before and after, or of how a body occupies a place. “Local presence” is a primitive relation.</li>
<li>The table of traditions uses seven atoms. It does not separate Zwingli from Calvin except on one, and the bundles are our reading of the documents.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("The Eucharist", body, 2, "", nav, foot), encoding="utf-8")


def build_baptism(site):
    here = site.ROOT / "site" / "theology" / "baptism"
    rows = json.loads((here / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Baptism")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t
    out = site.OUT / "theology" / "baptism"
    out.mkdir(parents=True, exist_ok=True)
    nav = (f'<a href="../../theology/">Theology</a> <a href="./">Baptism</a> '
           f'<a href="{site.REPO}">Source</a>')
    foot = ('<span>English texts, listed with what was read. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Baptism/literature.md">What was read</a>')
    tables = ""
    for key, title in (("efficacy", "What does baptism give, and what has faith to do with it?"),
                       ("faith", "Is it necessary, and when?"), ("validity", "When is a baptism valid?"),
                       ("traditions", "Where the traditions part")):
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
    body = f"""<h1>Baptism.</h1>
<p class="lead">What six traditions say about baptism: what it gives, whether the baptized person's own faith is needed, and who may be baptized, tried in Lean.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>Four sentences cannot all hold, and each tradition gives up a different one.</strong> Baptism gives the benefit to the unobstructed; the benefit needs the person's own faith; infants have no faith of their own; an infant is baptized and puts no obstacle in the way.</li>
<li><strong>Trent gives up that faith of one's own is needed.</strong> Grace is conferred “through the act performed” (sacraments VIII), and infants are baptized “in the faith alone of the Church” (baptism XIII).</li>
<li><strong>The Reformed give up that baptism confers.</strong> It is a sign and seal, and “grace and salvation are not so inseparably annexed unto it” (Westminster XXVIII.5).</li>
<li><strong>The Lutherans give up that infants have no faith.</strong> Luther says that infants' not believing “is not the case” (<cite>Large Catechism</cite>, Baptism §55), though baptism's validity rests on God's command and not on their faith (§57). This reads “faith” in Luther as it is read in Trent. Dositheus guarantees the benefits “by the faith of those that bring them” (decree 16), which answers the puzzle if that faith counts as the infant's.</li>
<li><strong>The Baptists give up baptizing infants.</strong> Those who profess faith “are the only proper subjects” of baptism (Confession of 1689, 29.2). That parts them from the Reformed, whose confession baptizes the infants of believers.</li>
<li><strong>Necessity decides who can agree.</strong> Trent, Augsburg IX and Dositheus say baptism is necessary and Westminster says it is not, so the Reformed bundle cannot be held with any of the others.</li>
<li><strong>Tertullian's delay is the best plan only if death time is known.</strong> If baptism forgives the sins before it, the later the better; if dying unbaptized is lost, baptism at birth is strictly better in every world where death comes first.</li>
<li><strong>Trent and Dositheus divide on baptism by a heretic only given a premise.</strong> It is that Dositheus's rule for the lay emergency baptizer covers a heretical one.</li>
</ul>
<p><strong>Verdict: needs a premise.</strong> Which sentence to give up is not decided by the proofs. The models say what each choice costs.</p>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>In English: Trent session 7 (canons on the sacraments in general and on baptism), the <cite>Augsburg Confession</cite> IX, Luther's <cite>Small Catechism</cite> IV and <cite>Large Catechism</cite> on baptism, the Heidelberg Catechism 69–74, the Westminster Confession XXVIII, the Baptist Confession of 1689 (28–29), the Methodist Article XVII, the Confession of Dositheus decree 16, Tertullian <cite>On Baptism</cite> 18, and Cyril of Jerusalem, <cite>Catechetical Lectures</cite> 3. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>The dispute over infant faith is old, and that Luther held that infants believe without making baptism depend on it is well known; David Scaer sets it against Zwingli, Calvin and Barth. Oliver Crisp argues that the Scots and Westminster confessions allow that the Spirit gives infants faith, or a disposition to it, in baptism: a Reformed reply that the bundle used here does not take. No earlier formalisation was found.</p>
<h2>Limits</h2>
<ul>
<li>No Latin, German or Greek was read. Calvin, Augustine and Cyprian's letters on heretical baptism were not read.</li>
<li>The models say nothing of the mode of baptism, of the Spirit's part, of the baptism of desire, or of the sins after baptism beyond what is counted.</li>
<li>The bundles are our reading of the documents.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("Baptism", body, 2, "", nav, foot), encoding="utf-8")


def build_predestination(site):
    here = site.ROOT / "site" / "theology" / "predestination"
    rows = json.loads((here / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Predestination")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t
    out = site.OUT / "theology" / "predestination"
    out.mkdir(parents=True, exist_ok=True)
    nav = (f'<a href="../../theology/">Theology</a> <a href="./">Predestination and free will</a> '
           f'<a href="{site.REPO}">Source</a>')
    foot = ('<span>English texts, listed with what was read. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Predestination/literature.md">What was read</a>')
    tables = ""
    for key, title in (("foreknowledge", "Does God's foreknowledge make the future necessary?"),
                       ("sovereignty", "Can the decree fix everything and the will be free?"),
                       ("election", "Who is elected, and why?"), ("traditions", "Where the traditions part")):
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
    body = f"""<h1>Predestination and free will.</h1>
<p class="lead">Whether God's foreknowledge, His decree and the creature's freedom can hold together, tried in Lean on the texts of five traditions.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>Infallible foreknowledge makes the event necessary only if it is fixed beforehand.</strong> Boethius's two necessities and Aquinas's reply to the objection are one move: “if He foreknows it, it will be” is necessary in every case, and the event is necessary only if the foreknowledge is already settled when it is made. Aquinas and Boethius deny that by putting God's knowing in an eternal present.</li>
<li><strong>A decree that fixes every act leaves no room for “could have done otherwise, the decree being as it is”.</strong> Westminster III.1 and IX.1 are consistent if freedom is acting from one's own will, and Trent's canon 4 is consistent with them if “can refuse” is a power that reaches beyond what the decree leaves open.</li>
<li><strong>God's will to save all, its being effective, and some being lost cannot all hold.</strong> Westminster takes the will that comes about to be a will for the elect, Dositheus makes the will depend on the creature's use of free will, and no document read denies that some are lost.</li>
<li><strong>Dositheus and Westminster cannot both be right about why God elects.</strong> Dositheus 3 has election follow the foreseen use of free will, Westminster III.5 has it not, and the Lutheran <cite>Solid Declaration</cite> (XI.88) sides with Westminster: there is no cause of election in us.</li>
<li><strong>Trent canon 17 and Westminster III.3 meet only given an identification.</strong> It is that being “foreordained to everlasting death” for sin is “predestined unto evil”.</li>
</ul>
<p><strong>Verdict: needs a premise.</strong> The proofs say what each choice costs; they do not say which is true.</p>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>In English: Boethius, <cite>Consolation</cite> V (H. R. James); Augustine, <cite>City of God</cite> V.9 (Dods); Aquinas, <cite>Summa</cite> I q.14 a.13 and q.19 a.8; Trent session 6 (chapters 12–13, canons 3–6, 15–17); the Westminster Confession III and IX; the Canons of Dort, Head I and Head III/IV art. 16; the Formula of Concord, Epitome XI and Solid Declaration XI.75 and 86–88; the Baptist Confession of 1689 (3 and 10); the Confession of Dositheus decree 3. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>The argument from foreknowledge to necessity in its modern form is Nelson Pike’s (1965), and the replies to it are old: Boethius and Aquinas put God’s knowing in eternity, the followers of Ockham call His past beliefs “soft” facts, and Norman Swartz holds that the argument simply commits a modal fallacy. Linda Zagzebski argues that the eternity reply meets a parallel argument, which is not tried here. That a decree fixing every act raises the charge that God is the author of sin, and that there are replies to it, is also long known. No earlier formalisation of the dispute between these confessions was found.</p>
<h2>Limits</h2>
<ul>
<li>No Arminian document could be read, so there is no Arminian bundle, and Molina's <cite>Concordia</cite>, Luther's <cite>Bondage of the Will</cite>, Calvin's <cite>Institutes</cite> III.21–24 and Augustine on grace were not read. No Latin, Greek or German was read.</li>
<li>The models say nothing of the difference between the will of precept and of decree beyond what is named, of limited atonement, of perseverance, or of middle knowledge.</li>
<li>The bundles are our reading of the documents.</li>
<li>Nothing here says whether any of these teachings is true.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("Predestination and free will", body, 2, "", nav, foot), encoding="utf-8")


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
<p>Catholic, Lutheran, Reformed, Orthodox and Wesleyan: the Council of Trent, the Lutheran confessions and the Joint Declaration of 1999, and where the five traditions part.
<h2><a href="trinity/">The Trinity</a></h2>
<p>Greek and Latin: the filioque, and what “is” means in “each person is God”.</p>
<h2><a href="eucharist/">The Eucharist</a></h2>
<p>Catholic, Orthodox, Lutheran, Reformed and memorialist: what “this is my body” says, where the body is, and whether the bread remains.</p>
<h2><a href="baptism/">Baptism</a></h2>
<p>Catholic, Orthodox, Lutheran, Reformed, Wesleyan and Baptist: what baptism gives, what faith has to do with it, and who may be baptized.</p>
<h2><a href="predestination/">Predestination and free will</a></h2>
<p>Catholic, Orthodox, Lutheran and Reformed: foreknowledge, the decree, election and the freedom of the will.</p>
<h2><a href="fragmentation/">Why the traditions divide</a></h2>
<p>How few independent premises account for every split recorded in the five doctrines above, and the order the traditions fall in.</p></div>""", 1)

    trows = json.loads((here / "traditions.json").read_text(encoding="utf-8"))
    for r in trows:
        for t in r["thms"]:
            assert "Justification." + t in thms or t in thms, t
    tlines = ""
    for r in trows:
        links = ""
        for t in r["thms"]:
            x = thms.get(t) or thms["Justification." + t]
            url = f"{site.REPO}/blob/{site.SHA}/{x['file']}#L{x['line']}"
            links += (f"<details><summary>Lean</summary><pre><code>{escape(x['source'])}</code></pre>"
                      f'<a href="{url}">{escape(t)}</a></details>')
        tlines += (f"<tr><th>{r['premises']}</th><td>{r['result']}</td>"
                   f"<td><strong>{escape(r['verdict'])}</strong>{links}</td></tr>")
    ttable = ("<h2>Where the five traditions part</h2><div class='scroll'><table><thead><tr><th>Bundles</th>"
              "<th>Result</th><th>Verdict</th></tr></thead><tbody>" + tlines + "</tbody></table></div>")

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

    write(out / "index.html", "Justification", f"""<h1>Do the condemnations still apply?</h1>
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
{ttable}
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


def build_fragmentation(site):
    here = site.ROOT / "site" / "theology" / "fragmentation"
    rows = json.loads((here / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Fragmentation")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t
    out = site.OUT / "theology" / "fragmentation"
    out.mkdir(parents=True, exist_ok=True)
    nav = (f'<a href="../../theology/">Theology</a> <a href="./">Why the traditions divide</a> '
           f'<a href="{site.REPO}">Source</a>')
    foot = ('<span>Built on the documents read for the five doctrines. Not reviewed by a theologian.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Fragmentation/literature.md">What was read</a>')
    tables = ""
    for key, title in (("count", "How many premises"), ("shape", "Who holds what"), ("limits", "What it does not say")):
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
    body = f"""<h1>Why the traditions divide.</h1>
<p class="lead">Is there a small set of premises that explains the divisions between the Catholic, Orthodox, Lutheran, Reformed, Wesleyan and Baptist traditions? On the documents read for justification, baptism, the eucharist, predestination and the Trinity, and on whether scripture suffices: among the seven positions read, if each disagreement turns on exactly one premise, at least seven premises are needed, and seven are enough. The number depends on which positions are compared. If a disagreement may turn on several at once, three are enough.</p>
<div class="prose">
<h2>What it comes to</h2>
<ul>
<li><strong>Twenty-three atoms divide the traditions.</strong> Each is one statement that two traditions' documents answer differently: that justification is a reckoning, that the will is passive in conversion, that the justified can lose grace, that the body is at the altar, that persons differ by relation only.</li>
<li><strong>Seven of them cannot share a premise.</strong> Faith alone, the will in conversion, loss of grace, the body on the altar, whether the supper gives the body to faith, the Latin counting of the persons, and infant baptism are parted pairwise by some tradition’s answers, so any set of premises that expresses them has at least seven members. Seven do express all twenty-three.</li>
<li><strong>The seven belongs to these seven positions.</strong> It counts patterns of dissent among the Catholic, Orthodox, Lutheran, Reformed, Wesleyan, memorialist and Baptist answers read. Leave out the Lutheran or the Wesleyan and five premises are enough; leave out any one of the others and six are; leave out the Orthodox, the memorialist and the Baptist and four are. Each is also the least possible.</li>
<li><strong>The seven depends on one premise per disagreement.</strong> The seven positions read all differ, so three yes-or-no answers are enough to tell them apart, and any atom is then some combination of the three. Two are not enough. Three such answers are only labels; the seven are named because each can be tied to texts.</li>
<li><strong>There is no single ladder.</strong> The Reformed hold what the Lutheran and the Wesleyan hold. The Wesleyan stands with the Reformed on how the body is given, the Lutheran on who converts the will.</li>
<li><strong>Infant baptism stands alone.</strong> The Baptists answer as the Reformed do on reckoned righteousness, conversion, perseverance and the supper, and refuse to baptize infants. No other premise separates the two.</li>
<li><strong>Scripture’s sufficiency is not the question of the will.</strong> The Wesleyan holds that scripture suffices and that the will is not passive. It goes with reckoned righteousness on every tradition read, though no text read derives one from the other.</li>
<li><strong>The Trinitarian split is on its own.</strong> Nothing else in the table moves with the Latin and Greek counting of causes.</li>
</ul>
<table><thead><tr><th></th><th>Righteousness reckoned, not made</th><th>Conversion is God’s alone</th><th>Grace is not tied to the means or lost</th><th>The body is given spiritually only</th><th>Infants are baptized</th></tr></thead>
<tbody><tr><th>Catholic, Orthodox</th><td>no</td><td>no</td><td>no</td><td>no</td><td>yes</td></tr>
<tr><th>Wesleyan</th><td>yes</td><td>no</td><td>no</td><td>yes</td><td>yes</td></tr>
<tr><th>Lutheran</th><td>yes</td><td>yes</td><td>no</td><td>no</td><td>yes</td></tr>
<tr><th>Reformed</th><td>yes</td><td>yes</td><td>yes</td><td>yes</td><td>yes</td></tr>
<tr><th>Baptist</th><td>yes</td><td>yes</td><td>yes</td><td>yes</td><td>no</td></tr></tbody></table>
<p><strong>Verdict: needs a premise.</strong> The count of seven is proved on the table of atoms, for these seven positions and for premises that each settle an atom alone. That each atom turns on one premise, and calling the atoms of one root a single principle, are ours.</p>
</div>
{tables}
<div class="prose">
<h2>Texts</h2>
<p>The primary texts of the five doctrine pages, and for the Lutheran cells on loss of grace, certainty and election, the <cite>Augsburg Confession</cite> XI, XII and XVIII, the Epitome III.6, IV.19 and XI, and the Solid Declaration XI. Beyond them, the Methodist Articles of Religion, the decree of Trent’s fourth session on scripture, Westminster I, the Epitome’s rule and norm, the Baptist Confession of 1689 (chapters 1–3, 9–11, 16–18 and 29–30 in the parts that bear on the table), and Dositheus 1–3 and 15–17. The paraphrases on this page are ours.</p>
<h2>Known before</h2>
<p>That Methodist and Reformed teaching on the supper are close, and that Lutherans side with the Reformed on grace in conversion, is familiar from the history of doctrine. Karl-Heinz Menke and Gisbert Greshake hold that one fundamental difference unfolds into the rest; on this table no single yes-or-no premise does that work. Sinan Ibaguner has set out Catholic and Orthodox differences in symbolic logic, and V. W. Couey has mapped the two-sided questions on which religious disputes turn; both were seen only in abstract. What is added here is that each cell is read from a document and the lower bound is proved on the condition stated.</p>
<h2>Limits</h2>
<ul>
<li>The count of seven is a minimum for these seven positions on the documents read, when each atom turns on one premise. More reading of them can raise it; comparing fewer of them lowers it.</li>
<li>No text read links the bread remaining, the presence lasting, or the sufficiency of scripture to any of the seven premises.</li>
<li>Apart from infant baptism the Wesleyan baptism cells are open, the Baptist ones too, the Memorialist cells are Zwingli on the supper only, and the Trinitarian atoms Latin and Greek only.</li>
<li>Nothing here says whether any of these teachings is true, or that the splits were caused by these premises.</li>
</ul>
</div>"""
    (out / "index.html").write_text(site.page("Why the traditions divide", body, 2, "", nav, foot), encoding="utf-8")
