# Consciousness, moral status and death: first results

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
  theories says when experience feels good or bad.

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

- A theory of valence, and probabilities: verdicts here are not degrees of belief.
- Higher-order, recurrent-processing and predictive theories.
- Death and moral status are not yet joined in one system.
- Birch's framework, unread at first hand.
