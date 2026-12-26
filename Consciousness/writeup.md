# Consciousness, moral status and death

The question and the sources are in `literature.md`. Every fact about an entity
below is a stipulation. The proofs are short: the work is in saying which
premises a verdict uses.

## The system (`Table.lean`)

A theory of experience, a set of moral principles and the facts about an entity
give each question one of four verdicts: yes, no, open, or inconsistent. “Yes”
and “no” are proved to hold in every model the premises allow.

Status, on workspace / integrated information / biological naturalism /
midbrain. The profiles are stipulated for illustration.

| Profile | Experience suffices and is necessary | Experience or agency suffices | Felt experience suffices and is necessary |
|---|---|---|---|
| Adult human | yes / yes / open / yes | yes / yes / yes / yes | open / open / open / open |
| Bee-like | no / yes / open / yes | yes / yes / yes / yes | no / open / open / open |
| Language-model-like | no / no / no / no | open / open / open / open | no / no / no / no |
| Workspace robot | yes / no / no / no | yes / yes / yes / yes | open / no / no / no |

The page shows seven profiles under six positions; each grid is a theorem
(`grid_experience` and the rest), and the page reads its cells from the theorem
statements.

For every theory here and every profile:

- Principles that only say what suffices never deny status.
- Principles that only say what is necessary never grant it.
- Where only felt experience counts, no verdict is “yes”: none of these
  theories says when experience feels good or bad. That takes an account of
  valence (below).

Biological naturalism, the necessity of experience and the sufficiency of agency
are inconsistent of an agent that is not alive. So someone who holds to
biological naturalism and counts such an agent morally must give up that
experience is necessary.

## Two rules of doubt

Read “a being not known to lack status is to be treated as having it” (the shape
of the Council's sentence about death) against principles that only say what
suffices: it counts everything, a stone included. Read “a realistic possibility
of experience” as “some live theory affirms it”: a stone is not counted. The
first rule needs a premise about what is necessary before it can be carried from
death to moral status. Both readings are ours, not the authors'.

## Feeling good or bad (`Valence.lean`)

Five accounts, each read as: an experience feels good or bad exactly when the
being has one fact. A felt character nothing explains (felt quality); being
wanted or not for its own sake (desire); representing something as good or bad
(evaluativism); commanding more or less of itself, or something about body or
world (the two imperativisms). Each fact is about the being's experiences. Which
being has which is stipulated.

- Where the fact is present, a principle about felt experience gives exactly the
  verdicts on status of the same principle about experience. So the position
  that only felt experience counts gets the grid of the position that experience
  counts. Where the fact is absent it denies status to everything.
- An adult who is conscious by the workspace theory and has none of the facts has
  status if experience suffices and none if only felt experience counts.
- The accounts agree about a being exactly when it has all five facts or none.
- Only felt quality can tell apart two beings alike in every functional fact.
- Butlin and others suspect that conscious agents feel good and bad because they
  must evaluate options. Read as “an agent represents its options as good or
  bad, in experience”, the reason carries them there on evaluativism and on none
  of the others. “In experience” is needed: Carruthers holds that valence can be
  unconscious.

These are short. The five facts are independent in the model: any link between
them would be a further premise. Carruthers argues for one: a state commanding
more or less of itself also represents value. Which of good or bad an experience feels is not modelled, so
Barlassina's proud general and proud saint, who represent alike and feel
opposite things, are not stated. Heathwood's account is of sensory experience
only. Joffily and Coricelli's quantity is a definition inside a model and is not
taken as an account of feeling.

## Feeling and homeostasis (`Homeostasis.lean`)

One premise and three demands. The premise, `FeltAtRoot`: whatever has
experiences has some that feel good or bad (Solms; Singer and Damasio, on our
reading that nothing conscious lacks it). Seth and
Panksepp do not hold it. The demands: several needs that must be
ranked (Solms), the brainstem theory of the table, and life (Seth, necessary
only).

- With the premise, an account of valence whose fact a being lacks leaves no room
  for that being to be conscious. Where a theory says it is conscious, the three
  are inconsistent. So the premise decides between these: give up the neutral
  experience or give up the account.
- With the premise, a view counting only felt experience no longer differs from
  one counting experience, so `sentientist_never_gets_yes` does not apply.

Status, where only felt experience counts:

| Being | Ranked needs | Brainstem | Life |
|---|---|---|---|
| Built agent with several needs | yes | no | no |
| Thermostat | no | no | no |
| Single cell | no | no | open |
| Adult | yes | yes | open |

Two views that both start from homeostasis give opposite answers on the built
agent. Held together they say that only the living rank several needs of their
own, so whoever holds both must say that no built agent does unless it is alive.

These are short. The work is in saying which fact each view asks for. “Ranked
needs” flattens Solms's mechanism, which is precision-weighting of prediction
errors, into one yes-or-no fact.

## Carrying a theory over (`Transfer.lean`)

A theory found to hold in humans does not reach the machine without a premise
that nothing else in the human background matters. Butlin and others already say
so; the module states the premise and gives the model where it fails.

## How the theories are simplified

Each is one line of logic. “Workspace” stands for the four global workspace
indicators taken together. Integrated information theory becomes a yes-or-no
fact about integration, with nothing of its measure. The midbrain theory is read
as necessary and sufficient; the source gives sufficiency, and necessity only of
a kind of integration. “Stopped circulating” stands for the sceptics' standard
and irreversibility is taken as given throughout.

## Death (`Death.lean`)

| Patient | Circulatory | “Vital work” | Higher-brain |
|---|---|---|---|
| Vegetative, breathing | alive | alive | dead |
| Total brain failure, ventilated | alive | dead | dead |

The second row needs the loss of openness to the world as well as of
consciousness: the Council makes consciousness enough for life, not necessary.

The higher-brain account does not say which tissue carries consciousness. For a
patient who has lost the cortex and kept the midbrain, it gives “dead” on a
cortical theory and “alive” on Merker's. Its verdict waits on a theory of
consciousness, as the verdicts on machines do.

## Death and moral status together (`Joined.lean`)

A standard of death, a moral position, a theory of experience and a patient. The
five patients are stipulated: a healthy adult, one in end-stage dementia, one
vegetative and breathing, one with total brain failure on a ventilator, and a
corpse. Each is stipulated to have had wishes about their treatment. The
vegetative patient is stipulated to have the midbrain activity and no workspace,
and the patient with brain failure to have neither.

The *moral view* (Nowak; the appeal to morality goes back to Veatch) says that to
die is to lose moral status. It is read here at one time, without
irreversibility. McMahan and Lizza defend the higher-brain standard from what we
are, not from status.

- **It needs a necessary condition.** With premises that only say what suffices
  for status, no one is ever known to be dead, a corpse included. Nowak supplies
  one: there is no moral status without evaluative capacities.
- **Past interests.** Nair-Collins argues that the brain-dead and the severely
  demented are on a par as to surviving interests. If such interests are enough
  for status, then on the moral view neither the brain-dead patient nor
  the invested corpse is dead, on any of the theories. Added to Nowak's
  necessary condition, the premises clash, except that naturalism alone leaves
  room for the patient with brain failure to be feeling.
- **Restrictions without status.** McMahan holds that a corpse has no rights and
  that some treatment of it is still ruled out. Kept apart from status, with
  experience as what status goes with, the restriction goes with death: the
  invested corpse is dead and protected on every theory, and so is the patient
  with brain failure except on naturalism, which leaves the death open. Counted
  as status, it leaves no one of them dead.
- **A healthy adult.** Where only felt experience counts, none of the theories
  says that a healthy adult is morally alive. The premise that experience is
  felt at root does, except on naturalism.

A standard *fits* when on every patient it says dead exactly of those without
status. The moral view fits by definition. For the other three:

| Position | Standard | Workspace | Integration | Naturalism | Midbrain |
|---|---|---|---|---|---|
| Experience | circulatory | no | no | open | no |
| | vital work | no | no | open | **yes** |
| | higher-brain | yes | yes | yes | yes |
| Felt only | circulatory | no | no | open | no |
| | vital work | no | no | open | open |
| | higher-brain | open | open | open | open |
| Experience, or past interests | all three | no | no | no | no |
| Felt only, and past interests | all | clash | clash | clash | clash |

So on these patients the Council's standard agrees with "status goes with
experience" on the midbrain theory (naturalism leaves it open, and on the other
two they part), and the higher-brain standard agrees with it on all of them. It
parts from a view on which only feeling counts: a conscious being that feels nothing good or bad is
alive by the one and dead by the other.

A standard that does not fit is thereby faulted only for someone who holds death
to be a moral matter. Nair-Collins holds that the brain-dead are alive as
organisms and argues what may be done to them separately; McMahan has two deaths,
and does not ask the organism's to track status.

Already argued in the literature: that the higher-brain standard suits a view on
which consciousness is what matters; that where the capacity for consciousness
sits settles whether a vegetative patient has died on it (McMahan); that
restrictions can outlast status (McMahan); and that past interests keep the
brain-dead alive on the moral view, with Nowak's reply.

## Kleiner and Hoel, Theorem 4.3 (`Falsification.lean`)

The theorem: if inference and prediction data are strictly dependent, the theory
is already falsified or empirically unfalsifiable. With strict dependence as
defined (over all possible datasets), the disjunction fails when a possible
report never occurs: two reports, one of which occurs; the theory predicts that
one. It is not falsified on what occurs and is on what does not.

Adding that every possible report occurs gives the theorem. The paper's proof
takes the possible datasets to contain only contents that arise in experiments
(eq. 13), which amounts to that premise, though the text introducing them says
they include datasets that could not arise in the actual world. If instead any
prediction content can meet any report, strict dependence leaves only one
prediction content.

Checked against arXiv version 3; the journal version (doi 10.1093/nc/niab001)
has the same definition and step. Their substitution theorem
(3.10) is not checked.

## Not done

- Probabilities: verdicts here are not degrees of belief.
- Which of good or bad is felt.
- Higher-order, recurrent-processing and predictive theories.
- Irreversibility, and the time at which status is had: whether the dead can be
  wronged in the person who lived is not modelled.
- Relations of care as a ground of status.
- Birch's framework, unread at first hand.
