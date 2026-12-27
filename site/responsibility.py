"""The responsibility page, built by site/build.py into _site/responsibility/.

The table of which test is within which is read from the statements of the theorems in Responsibility/Capacity.lean,
so the page and the proofs cannot disagree. Fails if a theorem is gone or a list changes shape.
"""
import json, re
from html import escape

# in the order of `tests` in Capacity.lean: constructor, name, what it asks
TESTS = [
    ("aristotle", "Aristotle", "Did the agent not know who, what or with what, without being at fault for that by drinking?"),
    ("mnaghten", "M’Naghten", "Through disease of the mind, did the agent not know the nature of the act, or not know it was wrong?"),
    ("kansas", "Kansas", "Did the agent lack the mental state the offence requires?"),
    ("german", "German §20", "Through a disorder, was the agent unable to see the wrong of the act, or to act on that insight?"),
    ("rome", "Rome art. 31", "Through a disorder or blameless intoxication, was the capacity destroyed to appreciate the act’s nature or unlawfulness, or to control it?"),
    ("modelCode", "Model Penal Code §4.01", "Through a disorder, did the agent lack substantial capacity to appreciate the wrong, or to conform?"),
]
# theorem, button, what is assumed
STEPS = [
    ("as_worded", "Nothing assumed", "The facts may combine in any way."),
    ("knowing_read_as_capacity", "Knowing is capacity",
     "For a person with a disorder, not knowing is the same as having no capacity to know."),
    ("nature_before_wrong_alone", "Nature before wrong",
     "Whoever does not know what they are doing does not know that it is wrong."),
    ("both_bridges", "Both", "Knowing is capacity, and nature comes before wrong."),
    ("without_intoxication", "Both, no blameless intoxication",
     "The two premises above, and no one is intoxicated without fault."),
    ("aristotle_within_kansas", "Ignorance removes intent",
     "Not knowing what one is doing is lacking the required intent."),
]
STYLE = """<style>
.heats { max-width: 42rem; }
.heats h3 { margin-bottom: 0; }
.picker[hidden] { display: none; }
.heat { table-layout: fixed; font-size: var(--text-sm); }
.heat th:first-child { width: 28%; }
.heat thead th { hyphens: manual; overflow-wrap: anywhere; }
.heat td { text-align: center; border: 2px solid var(--color-paper); padding: .35rem .1rem; }
.c-yes { background: #2166ac; color: #fff; }
.c-no { background: var(--color-sheet); color: var(--color-ink); box-shadow: inset 0 0 0 1px var(--color-rule-2); }
.c-self { background: #888; color: #fff; }
</style>"""
# without scripts the buttons stay hidden and every table shows, one under another
SCRIPT = """<script>
for (const picker of document.querySelectorAll(".picker")) {
  const heats = [...picker.nextElementSibling.children];
  const show = i => {
    heats.forEach((heat, j) => heat.hidden = j !== i);
    [...picker.children].forEach((b, j) => b.setAttribute("aria-pressed", j === i));
  };
  picker.addEventListener("click", e => e.target.dataset.i && show(+e.target.dataset.i));
  picker.hidden = false;
  show(0);
}
</script>"""


def pairs(source):
    """The list of (within, containing) in the statement of an inclusion theorem."""
    said = re.findall(r"\(\.(\w+),\s*\.(\w+)\)", source.split(":= by")[0])
    names = {t[0] for t in TESTS}
    assert said and all(a in names and b in names for a, b in said), source
    return set(said)


def build(site):
    rows = json.loads((site.ROOT / "site" / "responsibility" / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Responsibility")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t

    source = (site.ROOT / "Responsibility" / "Capacity.lean").read_text(encoding="utf-8")
    listed = re.search(r"def tests : List Test := \[(.*?)\]", source)[1]
    assert [n.strip().lstrip(".") for n in listed.split(",")] == [t[0] for t in TESTS]

    def lean(*names):
        out = ""
        for t in names:
            x = thms[t]
            url = f"{site.REPO}/blob/{site.SHA}/{x['file']}#L{x['line']}"
            out += (f"<details><summary>Lean: {escape(t)}</summary><pre><code>{escape(x['source'])}</code></pre>"
                    f'<a href="{url}">In the source</a></details>')
        return out

    heats, buttons = "", ""
    head = "".join(f'<th scope="col">{name}</th>' for _, name, _ in TESTS)
    for i, (thm, title, said) in enumerate(STEPS):
        within = pairs(thms[f"Capacity.{thm}"]["source"])
        buttons += f'<button type="button" data-i="{i}">{title}</button>'
        body = ""
        for a, name, _ in TESTS:
            cells = "".join('<td class="c-self">–</td>' if a == b else
                            '<td class="c-yes">yes</td>' if (a, b) in within else '<td class="c-no">no</td>'
                            for b, _, _ in TESTS)
            body += f'<tr><th scope="row">{name}</th>{cells}</tr>'
        heats += (f"<div><h3>{title}</h3><p>{said}</p><div class='scroll'><table class='heat'><thead><tr><th></th>{head}"
                  f"</tr></thead><tbody>{body}</tbody></table></div>{lean('Capacity.' + thm)}</div>")
    asked = "".join(f"<dt><strong>{name}</strong></dt><dd>{what}</dd>" for _, name, what in TESTS)

    lit = f"{site.REPO}/blob/{site.SHA}/Responsibility/literature.md"
    nav = f'<a href="./">Responsibility</a> <a href="{site.REPO}">Source</a>'
    foot = f'<span>Not reviewed by a scholar of responsibility or law.</span><a href="{lit}">What was read</a>'
    body = f"""{STYLE}<h1>Who can be blamed, and on what premises.</h1>
<p class="lead">Arguments about moral responsibility and legal tests of it, checked in Lean.</p>
<div class="prose">
<p>Being owed something and being answerable for something are different. The first is a matter of what a being is, and is taken up under <a href="../consciousness/">consciousness and moral status</a>. The second attaches to an act, and depends on what the agent knew and could do at the time.</p>
<h2>What it comes to</h2>
<ul>
<li><strong>Responsibility among many hands fails or splits, short of a dictator.</strong> Braham and van Hees’s theorem holds, using their regularity assumption in the one direction they state it.</li>
<li><strong>The legal tests form a ladder only with premises added.</strong> Taken at their words, the only test within any other is the German one, within those of the Rome Statute and the Model Penal Code.</li>
<li><strong>Two sceptical arguments about blame are one lemma.</strong> Both need the past to have a first act. One lets blame start only in knowing wrongdoing, the other nowhere.</li>
<li><strong>A being can be blamable and owed nothing.</strong> Among the premises considered, there are exactly three combinations that rule it out.</li>
</ul>
<h2>Many hands</h2>
<p>Several people’s choices settle an outcome. A person is responsible for a feature of it if their choice was a needed part of what settled it, and they had a choice with a better chance of not being so. A <em>void</em> is a feature no one is responsible for. <em>Fragmentation</em> is two people responsible for different features.</p>
<p>Braham and van Hees (“Voids or Fragmentation”) show that with three or more outcomes and no voids and no fragmentation, some player can force any outcome: a dictator. It assumes a regularity of beliefs: a choice with the least chance of staying out of a set of outcomes has the most chance of staying out of the rest.</p>
<ul>
<li><strong>The theorem holds.</strong> Only which choices are best and worst at staying out matters, not the probabilities themselves. The printed proof of one lemma also uses the converse of the regularity assumption; the theorem does not need it.</li>
<li><strong>Three outcomes are needed.</strong> A yes that needs both of two people, each expecting the other to do as they do, has no void, no fragmentation and no dictator.</li>
<li><strong>Whether regularity is needed is open.</strong> Choosing by hand which choices are best and worst gives a game with no void, no fragmentation and no dictator, without regularity. No probabilities are shown to produce that choice.</li>
</ul>
{lean("Hands.dictatorial", "Hands.Chooser.premises", "Hands.Unanimity.two_outcomes", "Hands.Sharpness.needs_regularity")}
<h2>When is someone not to blame?</h2>
<p>Six tests, each cut down to what it says about knowledge, control and their causes.</p>
<dl>{asked}</dl>
<p>Choose what is assumed. A “yes” says that everyone the test of the row excuses, the test of the column excuses too.</p>
</div>
<div class="picker row" role="group" aria-label="Premises" hidden>{buttons}</div>
<div class="heats">{heats}</div>
<div class="prose">
<ul>
<li><strong>What was known is not what could be known.</strong> M’Naghten asks the first and the others the second. Someone with a disorder who could have known and did not is excused by M’Naghten and not by the German test or the Model Penal Code.</li>
<li><strong>M’Naghten’s first limb adds nothing to its second</strong>, given that nature comes before wrong. This is the holding in <cite>Clark v. Arizona</cite>.</li>
<li><strong>Kansas is a different test.</strong> A man who kills because he believes a dog ordered it has the intent, and is excused by M’Naghten and not by Kansas.</li>
</ul>
{lean("Capacity.knowing_is_not_capacity", "Capacity.clark", "Capacity.dog")}
<p>Left out: Aristotle’s conditions on regret and compulsion, the Model Penal Code’s rules on intoxication, and the German offence of getting drunk. Self-made intoxication is what Aristotle and the Rome Statute will not let count.</p>
<h2>Two regresses</h2>
<p>Ignorance excuses unless it is itself to blame, and it is to blame only through an earlier act: so, argue Zimmerman and Rosen, all blame goes back to someone knowingly doing wrong. G. Strawson’s basic argument: to be responsible for what you do you must be responsible for how you are, and so for something earlier, without end: so no one is responsible.</p>
<p>Both are one lemma. If blame for an act is sent back to an earlier one unless blame can start there, and there is a first act, then all blame goes back to a start. The first argument says starts are knowing wrongs; the second says there are none. With an unending past neither conclusion follows. And if there is even one kind of act where blame can start, someone can be to blame.</p>
{lean("Tracing.origin", "Tracing.all_blame_is_from_knowing_wrong", "Tracing.nobody", "Tracing.needs_a_first_act", "Tracing.one_start_is_enough")}
<h2>Blamable and owed nothing?</h2>
<p>Join the theories of experience and principles of moral status from <a href="../consciousness/">the consciousness pages</a> to four premises about answering for an act: agency with knowledge and control is enough (List); it is needed; awareness is needed (Levy), read as having a global workspace; being able to suffer is needed (Sparrow).</p>
<p>No being is accountable and owed nothing in exactly these cases:</p>
<ol>
<li>agency is enough for status, and accountability needs an agent with knowledge and control;</li>
<li>accountability needs the ability to suffer, and experience, or felt experience, is enough for status;</li>
<li>on the workspace theory, accountability needs awareness, and experience is enough for status.</li>
</ol>
<p>On every other combination some being can be blamed and is owed nothing. The reverse, a being owed something that is not accountable for what it did unknowingly, is never ruled out. That there can be accountable agents with no moral significance of their own is List’s statement; Sparrow denies it.</p>
{lean("Joined.none_accountable_unowed_iff", "Joined.owed_not_accountable")}
<h2>Known before</h2>
<p>The theorem on voids is Braham and van Hees’s. The premises of the ignorance regress and the replies to each are set out in the <cite>Stanford Encyclopedia</cite> and the work it cites. That M’Naghten’s cognitive limb is contained in its moral limb is the holding in <cite>Clark</cite>. That agents can be accountable and owed nothing is stated by List. What is added is that each verdict is machine-checked, the premises it uses are named, the theorem on voids needs only one direction of regularity, and the cases that rule out a blamable being owed nothing are listed in full.</p>
<h2>Limits</h2>
<ul>
<li>A verdict says what follows from premises, not which premises are true.</li>
<li>The facts about acts and beings are stipulations.</li>
<li>Degrees of responsibility, control as what someone would have done, group agents and the “responsibility gap” for machines are <a href="{lit}">surveyed</a> and not formalised.</li>
<li>Aristotle was read in English only. The published version of Braham and van Hees was not read; what is said here is about the preprint.</li>
</ul>
</div>"""
    out = site.OUT / "responsibility"
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(site.page("Responsibility", body, 1, SCRIPT, nav, foot), encoding="utf-8")
