# Unconceived: what a proof checker asks of Berkeley

## The question

What has to be assumed to get from "we perceive only ideas" to a world with no
matter in it and a God behind its order? I wrote the arguments of Part I of the
*Principles*, and its Introduction, in Lean, a language whose proofs are checked by machine.

This does not show whether Berkeley is right. It shows what has to be assumed for
a conclusion to follow, in one translation of his words into logic. The division
into 61 arguments is mine. With the sections listed as carrying none, it accounts
for the 25 of the Introduction and the 156 of Part I.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up situation where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises left out, or badly translated.

Many theorems are very short. A short proof means that once the premise is
written down there is little left to do; the content is in the premise.

## Where it turns

- **Conception** (`master`, `master_needs_truthful`, `master_needs_about`,
  `master_needs_shifted_content`). Three premises leave nothing unconceived. The
  argument is Kearns's reading, after Church and Fitch. It fails if one may
  conceive falsely, or conceive what is so here without its being so where one
  conceives it.
- **Contents** (`about_needs_structured_contents`). If what is conceived is only
  the set of situations where it is true, conceiving anything conceives
  everything.
- **Primary qualities** (`converse_refutes_mind_only`). "Where therefore the other
  sensible qualities are, there must these be also" is the converse of what is
  needed. §99 has it the needed way round.
- **Attention** (`inseparable_iff_attention`). Even the right way round, "no idea
  of extension lacks colour" rules out conceiving colourless extension just when
  colour cannot be left out of account. Introduction §16 lets one leave things out
  of account.
- **Locke's triangle** (`likeness_in_every_respect_stands_for_one`). An idea may
  leave the angle unsaid without contradiction. It cannot if ideas stand for
  things only by exact likeness, which is Pearce's account of Berkeley's case.
- **Locke as attention** (`omission_is_attention`,
  `omission_needs_no_particular`). Read Locke's abstraction as attending to part
  of a particular, as Winkler and Ayers do, and the case against the triangle
  does not touch it; §16 grants the attention. The case that abstract ideas are
  useless then holds just when some particular is to hand. Dropping every
  go-between (`any_go_between_can_be_dropped`) drops Berkeley's particular too.
- **The particular triangle** (`all_figures_iff_proved`,
  `settled_figures_need_cases`). Berkeley's method is sound. That it reaches
  everything true of all triangles calls on a figure with only the mentioned
  qualities, which is Locke's.
- **Likeness** (`likeness_iff_no_shared_quality`,
  `likeness_needs_more_than_structure`). As shared quality the principle is the
  conclusion; as shared pattern it is false.
- **Number** (`number_not_from_the_mind`). Varying with what is counted is not
  varying with the mind.
- **Power** (`passivity_needs_power_quality`, `rule_iff_same_successor`). That no
  power is perceived in an idea leaves ideas free to fix what follows them.
- **Mechanism** (`hidden_parts_give_any_course`). Hidden parts supply a rule for
  any course of ideas, so the need for rules picks out no mechanism.
- **God** (`each_caused_not_one_cause`, `owned_not_caused`). A cause for each idea
  is not one cause for all, nor is a common cause for every two
  (`pairwise_common_not_common`), and an owner is not a cause.

- **Heat and pain** (`one_sensation_needs_one_quality`, `degrees_needs_same_status`,
  `warmth_in_mind_needs_pleasure`). In the First Dialogue, that intense heat is a
  pain puts the heat in the mind only if what is perceived as one sensation is
  one quality; the lesser degrees stay out of it unless a quality has one status
  at every degree; and warmth, if an indolence and not a pleasure, is not put in
  the mind by the argument.

## What was known

The difficulties with the first argument, the master argument and §146 are known;
`literature.md` says whose.

## Limits

The text is one transcription with its editor's notes. A quality is modelled as
something a thing has or lacks, which leaves out degrees and determinables. The
*Dialogues* were read only in passages. The books of Winkler, Pappas and
Rickless were not obtained; where their views appear they are reported from
others or from an abstract. The models are small; many only show that a premise does not follow by
logic.
