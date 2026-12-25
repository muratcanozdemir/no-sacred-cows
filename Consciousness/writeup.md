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
- Accounts of valence from homeostasis, and which of good or bad is felt.
- Higher-order, recurrent-processing and predictive theories.
- Death and moral status are not yet joined in one system.
- Birch's framework, unread at first hand.
