"""The consciousness page, built by site/build.py into _site/consciousness/.

Every cell of the grids is read from the statement of a theorem in Consciousness/Table.lean, so the page and the
proofs cannot disagree. Fails if a theorem is gone or the profiles are not the ones the page names.
"""
import json, re
from html import escape

# in the order of `profiles` in Table.lean: name, then alive, workspace, integrated, midbrain, agent
PROFILES = [
    ("adult", "Adult human", "11111"),
    ("bee", "Bee-like", "10111"),
    ("vegetative", "Vegetative patient", "10010"),
    ("languageModel", "Language-model-like, or a stone", "00000"),
    ("agenticModel", "The same, acting as an agent", "00001"),
    ("workspaceRobot", "Robot with a workspace", "01001"),
    ("neuromorphicAgent", "Brain-like hardware, agent", "00101"),
]
THEORIES = [("Workspace", "Work\u00adspace"), ("Integrated information", "Integr."),
            ("Biological naturalism", "Biol."), ("Midbrain", "Mid\u00adbrain")]
# theorem, title, what is assumed
POSITIONS = [
    ("grid_experience", "Experience", "Status if and only if there is experience."),
    ("grid_experienceOrAgency", "Experience or agency", "Experience is enough, and so is agency."),
    ("grid_experienceSuffices", "Experience is enough", "Nothing is said about what lacks it."),
    ("grid_experienceNecessary", "Experience is needed", "Nothing is said about what has it."),
    ("grid_feltOrAgency", "Felt experience or agency", "Experience that feels good or bad is enough, and so is agency."),
    ("grid_agencyNeedingExperience", "Agency, but experience is needed",
     "Agency is enough, and nothing without experience has status."),
]
# theorem, title, what is assumed, for the standards of death
FITS = [
    ("fits_experience", "Experience", "Status if and only if there is experience."),
    ("fits_felt", "Felt experience only", "Status if and only if some experience feels good or bad."),
    ("fits_experiencePast", "Experience or past interests", "Experience is enough, and so are wishes once held."),
    ("fits_feltPast", "Felt only, and past interests", "Nothing without felt experience counts, and wishes once held are enough."),
]
STANDARDS = ["Circulation", "Vital work", "Higher brain", "Moral view"]
FIT = {"yes": "fits", "no": "breaks", "openQ": "open", "inconsistent": "clash"}
CELL = {"yes": "yes", "no": "no", "openQ": "open", "inconsistent": "clash"}
STYLE = """<style>
.heats { max-width: 42rem; }
.heats h3 { margin-bottom: 0; }
.picker[hidden] { display: none; }
.heat { table-layout: fixed; font-size: var(--text-sm); }
.heat th:first-child { width: 36%; }
.heat thead th { hyphens: manual; }
.heat td { text-align: center; border: 2px solid var(--color-paper); padding: .35rem .1rem; }
.c-yes { background: #2166ac; color: #fff; }
.c-no { background: #f4a259; color: #1a1a1a; }
.c-openQ { background: var(--color-sheet); color: var(--color-ink); box-shadow: inset 0 0 0 1px var(--color-rule-2); }
.c-inconsistent { background: #222; color: #fff; }
.legend span { display: inline-block; padding: 0 .5rem; margin-right: .3rem; }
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


def grid(source):
    """The verdicts in the statement of a `grid` theorem, a list for each profile."""
    said = re.findall(r"\.(yes|no|openQ|inconsistent)\b", source.split(":=")[0])
    assert len(said) == len(PROFILES) * len(THEORIES), source
    return [said[i:i + len(THEORIES)] for i in range(0, len(said), len(THEORIES))]


def build(site):
    rows = json.loads((site.ROOT / "site" / "consciousness" / "results.json").read_text(encoding="utf-8"))
    thms = site.theorems("Consciousness")
    for r in rows:
        for t in r["thms"]:
            assert t in thms, t

    table = (site.ROOT / "Consciousness" / "Table.lean").read_text(encoding="utf-8")
    listed = re.search(r"(?s)def profiles : List Facts :=\s*\[(.*?)\]", table)[1]
    assert [n.strip() for n in listed.split(",")] == [p[0] for p in PROFILES]
    for name, _, bits in PROFILES:
        facts = re.search(rf"def {name} : Facts := ⟨(.*?)⟩", table)[1]
        assert "".join("1" if f.strip() == "true" else "0" for f in facts.split(",")) == bits, name

    def lean(*names):
        out = ""
        for t in names:
            x = thms[t]
            url = f"{site.REPO}/blob/{site.SHA}/{x['file']}#L{x['line']}"
            out += (f"<details><summary>Lean: {escape(t)}</summary><pre><code>{escape(x['source'])}</code></pre>"
                    f'<a href="{url}">In the source</a></details>')
        return out

    def yn(bits):
        return "".join(f"<td>{'yes' if b == '1' else 'no'}</td>" for b in bits)

    facts = "".join(f"<tr><th>{label}</th>{yn(bits)}</tr>" for _, label, bits in PROFILES)
    heats, buttons = "", ""
    for i, (name, title, said) in enumerate(POSITIONS):
        buttons += f'<button type="button" data-i="{i}">{title}</button>'
        head = "".join(f'<th scope="col" title="{full}">{short}</th>' for full, short in THEORIES)
        body = ""
        for (_, label, _), line in zip(PROFILES, grid(thms[f"Table.{name}"]["source"])):
            cells = "".join(f'<td class="c-{v}">{CELL[v]}</td>' for v in line)
            body += f'<tr><th scope="row">{label}</th>{cells}</tr>'
        heats += (f"<div><h3>{title}</h3><p>{said}</p><table class='heat'><thead><tr><th>Profile</th>{head}</tr></thead>"
                  f"<tbody>{body}</tbody></table>{lean('Table.' + name)}</div>")

    fits, fit_buttons = "", ""
    for i, (name, title, said) in enumerate(FITS):
        fit_buttons += f'<button type="button" data-i="{i}">{title}</button>'
        head = "".join(f'<th scope="col" title="{full}">{short}</th>' for full, short in THEORIES)
        body = ""
        # the statement lists a line for each standard, so it is as wide as `THEORIES` and as long as `STANDARDS`
        said_fits = re.findall(r"\.(yes|no|openQ|inconsistent)\b", thms[f"Joined.{name}"]["source"].split(":=")[0])
        assert len(said_fits) == len(STANDARDS) * len(THEORIES), name
        for j, label in enumerate(STANDARDS):
            line = said_fits[j * len(THEORIES):(j + 1) * len(THEORIES)]
            cells = "".join(f'<td class="c-{v}">{FIT[v]}</td>' for v in line)
            body += f'<tr><th scope="row">{label}</th>{cells}</tr>'
        fits += (f"<div><h3>{title}</h3><p>{said}</p><table class='heat'><thead><tr><th>Standard</th>{head}</tr></thead>"
                 f"<tbody>{body}</tbody></table>{lean('Joined.' + name)}</div>")

    nav = f'<a href="./">Consciousness</a> <a href="{site.REPO}">Source</a>'
    foot = ('<span>Not reviewed by a scholar of consciousness, ethics or law.</span>'
            f'<a href="{site.REPO}/blob/{site.SHA}/Consciousness/literature.md">What was read</a>')
    body = f"""{STYLE}<h1>Who counts, and on what premises.</h1>
<p class="lead">A theory of consciousness, a moral principle and some facts about a being: what follows about its moral status, checked in Lean.</p>
<div class="prose">
<p>“Consciousness” is not one of the answers here. The questions are whether a being has experience, whether that experience feels good or bad, and whether the being has moral status: whether it matters morally for its own sake.</p>
<h2>What it comes to</h2>
<ul>
<li><strong>A “no” always rests on a premise about what is necessary.</strong> Principles that only say what is enough for status never deny it to anything.</li>
<li><strong>A “yes” always rests on a premise about what is enough.</strong> Principles that only say what is necessary never grant it.</li>
<li><strong>No theory of consciousness says which experience feels good or bad.</strong> Where only felt experience counts, none of them alone yields a “yes”, for any being. An account of valence has to be added.</li>
<li><strong>Agency moves the argument off consciousness.</strong> If agency is enough, every agent counts on every theory. Holding that too with biological naturalism and the need for experience is contradictory for an agent that is not alive.</li>
<li><strong>A rule of doubt taken from death needs a limit.</strong> “Treat as having status whatever is not known to lack it”, with principles that only say what is enough, counts a stone. “Some live theory affirms experience” does not count it.</li>
</ul>
{lean("Table.no_denial_without_necessity", "Table.no_grant_without_sufficiency", "Table.sentientist_never_gets_yes", "Table.routes_clash", "Table.first_rule_counts_everything", "Table.second_rule_spares_the_stone")}
<h2>The beings</h2>
<p>These profiles are stipulations. Whether any real bee, patient, model or robot matches one is an empirical question that nothing here settles.</p>
</div>
<div class="scroll"><table><thead><tr><th>Profile</th><th>Alive</th><th>Workspace</th><th>Integrated</th><th>Midbrain activity</th><th>Agent</th></tr></thead><tbody>{facts}</tbody></table></div>
<div class="prose">
<h2>The theories</h2>
<dl>
<dt><strong>Workspace</strong></dt><dd>Experience if and only if there is a global workspace.</dd>
<dt><strong>Integrated information</strong></dt><dd>Experience if and only if the causal structure is integrated, whatever is computed.</dd>
<dt><strong>Biological naturalism</strong></dt><dd>Only the living have experience. It does not say which of them.</dd>
<dt><strong>Midbrain</strong></dt><dd>Experience if and only if there is the midbrain activity Merker describes. No cortex is needed.</dd>
</dl>
<p>Each is one line of logic. The workspace line stands for several indicators at once, integrated information theory has nothing of its measure, and Merker gives the midbrain activity as sufficient and only a kind of integration as necessary.</p>
<h2>The verdicts</h2>
<p>Choose a moral position. Each cell answers: has this being moral status?</p>
<p class="legend"><span class="c-yes">yes</span> in every case the premises allow. <span class="c-no">no</span> in every such case. <span class="c-openQ">open</span> the premises allow both. <span class="c-inconsistent">clash</span> the premises cannot all hold of this being, so one of them must go.</p>
</div>
<div class="picker row" role="group" aria-label="Moral position" hidden>{buttons}</div>
<div class="heats">{heats}</div>
<div class="prose">
<p>On these profiles, requiring that experience be felt, and taking felt experience to be enough, gives the same grid as requiring experience without saying it is enough. Adding felt-experience-is-needed to agency gives the same grid as “Agency, but experience is needed”.</p>
{lean("Table.felt_as_necessity", "Table.felt_agency_as_experience_agency")}
<h2>Feeling good or bad</h2>
<p>Five accounts of what makes an experience feel good or bad, each read as asking for one fact about the being’s experiences:</p>
<dl>
<dt><strong>Felt quality</strong></dt><dd>A felt character that nothing further explains.</dd>
<dt><strong>Desire</strong></dt><dd>The subject wants the experience, or wants it not, for its own sake (Heathwood).</dd>
<dt><strong>Evaluativism</strong></dt><dd>The experience represents something as good or bad for the subject (Carruthers, Bain).</dd>
<dt><strong>Reflexive imperativism</strong></dt><dd>It commands more of itself, or less (Barlassina and Hayward).</dd>
<dt><strong>World-directed imperativism</strong></dt><dd>It commands something about the body or the world (Martínez, tentatively).</dd>
</dl>
<ul>
<li><strong>With the fact, “felt” reads as “experienced”.</strong> Each verdict on status is the one got by writing experience for felt experience in the principles. So “only felt experience counts” then gives the grid of “Experience”. Without the fact it denies status to every being.</li>
<li><strong>Experience without valence divides two positions.</strong> A conscious being lacking the fact has status if experience is enough, and none if only felt experience counts.</li>
<li><strong>The accounts agree about a being only if it has all five facts or none.</strong> Only felt quality can tell apart two beings alike in every function.</li>
<li><strong>“An agent must weigh its options” reaches feeling on one account.</strong> Butlin, Long and others suspect for that reason that conscious agents will feel good and bad. If weighing options is representing them as good or bad in experience, this follows on evaluativism and not on the other four. Representing alone is not enough, since valence may be unconscious (Carruthers).</li>
</ul>
<p>Which being has which fact is stipulated. The model treats the five facts as independent, so any link between them would be a further premise (Carruthers argues for one: a state that commands more or less of itself also represents value), and it does not say whether an experience feels good or feels bad. The cases meant to separate the accounts are the philosophers’ own, Barlassina’s among them, and Carruthers disputes those brought against evaluativism.</p>
{lean("Valence.feltView_with_the_fact", "Valence.feltView_without_the_fact", "Valence.felt_reads_as_experience", "Valence.where_the_two_views_part", "Valence.accounts_agree_iff", "Valence.only_felt_quality_looks_past_function", "Valence.conscious_agent_feels", "Valence.premise_alone_is_not_enough")}
<h2>Feeling and homeostasis</h2>
<p>Another family of views ties feeling to a body keeping itself within bounds. No one read here holds that this is enough: thermostats regulate and do not feel. They differ on what must be added. Solms asks for several needs that have to be ranked where no ready response will do, and expects such a thing can be built. Singer and Damasio place feeling in a mapping of the body centred on the brainstem, by a physiology present machines do not copy. Seth is drawn, without claiming proof, to the view that only living systems qualify, and counts experience with no emotional content as experience.</p>
<p>Some of these add that consciousness is affective at its root. Read as “nothing is conscious without feeling anything good or bad”, that is a premise with consequences: counting only felt experience then comes to the same as counting experience, and an account of valence whose fact a being lacks cannot be held together with that being’s being conscious. Where only felt experience counts, the three demands give:</p>
<div class="scroll"><table><thead><tr><th>Being</th><th>Ranked needs</th><th>Brainstem</th><th>Life</th></tr></thead><tbody>
<tr><th>A built agent with several needs</th><td>status</td><td>none</td><td>none</td></tr>
<tr><th>Thermostat</th><td>none</td><td>none</td><td>none</td></tr>
<tr><th>Single cell</th><td>none</td><td>none</td><td>open</td></tr>
<tr><th>Adult</th><td>status</td><td>status</td><td>open</td></tr>
</tbody></table></div>
<p>Solms’s condition and Seth’s, held together, say that only the living rank several needs of their own. The brainstem column is the midbrain theory above, taken by us to stand for Singer and Damasio’s view, and life is “living matter” above. Which being has which fact is stipulated, and each demand is one yes-or-no fact where its author gives a mechanism.</p>
{lean("Homeostasis.premise_and_missing_fact", "Homeostasis.premise_clashes_with_neutral_experience", "Homeostasis.felt_at_root_reads_as_experience", "Homeostasis.builtAgent_row", "Homeostasis.thermostat_row", "Homeostasis.cell_row", "Homeostasis.person_row", "Homeostasis.only_the_living_rank", "Homeostasis.builtAgent_splits_them")}
<h2>Death</h2>
<p>The President’s Council on Bioethics (2008) sets out the rival standards. Here are the two cases on which they part.</p>
<div class="scroll"><table><thead><tr><th>Patient</th><th>Circulation has stopped</th><th>“Vital work” has stopped</th><th>Capacity for consciousness is lost</th></tr></thead><tbody>
<tr><th>Vegetative, breathing</th><td>alive</td><td>alive</td><td>dead</td></tr>
<tr><th>Total brain failure, on a ventilator</th><td>alive</td><td>dead</td><td>dead</td></tr>
</tbody></table></div>
<p>The second row needs the loss of openness to the world as well as the loss of consciousness: for the Council, consciousness is enough for life but not needed for it. The higher-brain standard does not say which tissue carries consciousness. For a patient who has lost the cortex and kept the midbrain it says “dead” on a cortical theory and “alive” on Merker’s. So it waits on a theory of consciousness, as the verdicts on machines do.</p>
{lean("Death.vegetative", "Death.brain_failure", "Death.consciousness_not_needed_for_life", "Death.cortex_lost_cortical", "Death.cortex_lost_midbrain")}
<h2>Death and moral status together</h2>
<p>On one view, argued lately by Nowak in a line going back to Veatch, to die is to lose moral status. Put the standards of death beside the positions above, and take five patients: a healthy adult, one in end-stage dementia, one vegetative and breathing, one with total brain failure on a ventilator, and a corpse, each of whom once had wishes about their treatment. The vegetative patient is taken to have the midbrain activity and no workspace, and the patient with brain failure to have neither.</p>
<ul>
<li><strong>A moral definition of death needs a premise about what is necessary.</strong> With premises that only say what is enough for status, no one is ever known to be dead, a corpse included. Nowak supplies one: no status without the capacity to value.</li>
<li><strong>Past wishes outlive the body.</strong> Nair-Collins argues that the brain-dead and the severely demented are on a par as to surviving interests. If such interests are enough for status, then on this view neither the brain-dead patient nor the corpse is dead. Held with “only felt experience counts”, the premises clash, except that naturalism leaves room for the patient with brain failure to be feeling.</li>
<li><strong>A restriction need not be status.</strong> McMahan holds that a corpse has no rights and that respect for the one who lived in it still rules some treatment out. Kept apart from status, with experience as what status goes with, this leaves the corpse dead and protected on every theory, and likewise the patient with brain failure except on naturalism, which leaves the death open.</li>
<li><strong>A healthy adult.</strong> Where only felt experience counts, none of these theories says that a healthy adult is morally alive. That experience is felt at root does, except on naturalism.</li>
</ul>
<p>Which standard agrees with which position? Below, a standard fits when on every patient it says “dead” of exactly those without status. The moral view fits by definition wherever its premises can all hold.</p>
<p class="legend"><span class="c-yes">fits</span> on every patient. <span class="c-no">breaks</span> on some patient. <span class="c-openQ">open</span> the premises allow both. <span class="c-inconsistent">clash</span> the premises cannot all hold.</p>
</div>
<div class="picker row" role="group" aria-label="Position on status" hidden>{fit_buttons}</div>
<div class="heats">{fits}</div>
<div class="prose">
<p>The Council’s “vital work” standard agrees with “status goes with experience” on the midbrain theory. Naturalism leaves that open, and on the workspace and integration theories the two part. The higher-brain standard agrees with it on all of them, and parts from a view on which only feeling counts.</p>
<p>A standard that does not fit is faulted by this only if death is a moral matter. Nair-Collins holds that the brain-dead are alive as organisms and argues separately what may be done to them. McMahan holds that the organism and we die separately, and rests the higher-brain standard on what we are.</p>
{lean("Joined.never_known_dead", "Joined.past_interests_outlive_the_body", "Joined.past_interests_against_affect", "Joined.corpse_dead_yet_restricted", "Joined.brain_failure_restricted", "Joined.healthy_adult", "Joined.higher_brain_is_moral", "Joined.higher_brain_is_not_affect", "Joined.standards_match")}
<h2>From humans to others</h2>
<p>A condition found to go with experience in humans does not reach a machine or an animal without a further premise: that nothing else in the human background matters.</p>
{lean("carries_over", "does_not_carry_unaided")}
<h2>A step in Kleiner and Hoel not followed here</h2>
<p>Their Theorem 4.3 says that if inference and prediction data are strictly dependent, a theory of consciousness is already falsified or cannot be falsified. Strict dependence is defined over all possible datasets, while the proof takes these to contain only reports that arise in experiments. On the definition as stated, a theory can pass every report that occurs and fail on one that does not. Adding that every possible report occurs gives the theorem. This may be a misreading on our part.</p>
{lean("Falsification.falsified_or_unfalsifiable", "Falsification.neither_without_it")}
<h2>Known before</h2>
<p>That describing functions does not settle experience is Chalmers’s hard problem. That verdicts on machines depend on the theory assumed is set out by Butlin, Long and others, by Chalmers, and by Chandaria and others, who also attach probabilities. That a condition sufficient in humans may not carry over is stated by Butlin and others, citing Birch and Carruthers. That agency is a second route to moral status is argued by Long, Sebo and others. That the standards of death disagree about vegetative patients is the point of the debate. That the higher-brain standard suits a view on which consciousness is what matters, that where consciousness sits settles whether a vegetative patient has died on it, that restrictions can outlast status, and that past interests would keep the brain-dead alive on the moral view, with an answer to it, are in the literature. What is added here is that each verdict is machine-checked and the premises it uses are named.</p>
<h2>Limits</h2>
<ul>
<li>A verdict says what follows from premises, not how likely anything is.</li>
<li>Higher-order, recurrent-processing and predictive theories are left out.</li>
<li>Death and status are compared at one time. Irreversibility, and whether the dead can be wronged in the person who lived, are not modelled.</li>
<li>Bain, Birch, Block, Crisp, Bramble, Jonas, Martínez, Shewmon and Veatch, and the books of Damasio, DeGrazia, Lizza and McMahan, were not read at first hand, and religious and non-Western accounts are not covered.</li>
<li>Nothing here says whether any of these theories or principles is true.</li>
</ul>
</div>"""
    out = site.OUT / "consciousness"
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(site.page("Consciousness and moral status", body, 1, SCRIPT, nav, foot), encoding="utf-8")
