# Justification, Catholic and Lutheran: first results

A doctrine **falls under** a canon if it entails what the canon condemns, is
**clear** of it if it entails the denial, and otherwise **leaves it open**. The
texts and readings are in `literature.md`. Each result is only as good as the
way the sentences are put into Lean, and no theologian has reviewed it.

### Trent's canons against the Lutherans

| Question | Lutheran side | Result | Theorem |
|---|---|---|---|
| Formal cause, canon 10 | Formula | falls under | `FormalCause.formula_under_canon10` |
| Canon 11, renewal excluded from what makes righteous | Formula | falls under | `formula_under_canon11_part` |
| Canon 11, renewal not given at all | Formula | clear | `formula_clear_of_canon11_gift` |
| Canons 10 and 11 | Declaration §§22–23 | open | `declaration_open_on_canon10`, `…canon11` |
| Canon 9, no movement in the will needed | Formula, §21 | clear | `Will.clear_of_canon9_movement` |
| Canon 9, the will contributes nothing | Formula, §21 | falls under | `under_canon9_contribution` |
| Canon 4 as one description | Formula, §21 | clear | `clear_of_canon4_whole` |
| Canon 4 clause by clause | Formula, §21 | falls under | `under_canon4_each` |
| Canon 24, acceptance | §39, SD IV.35 | falls under | `Works.under_canon24_acceptance` |
| Canon 24, effects | §39 | open | `declaration_open_on_effects` |
| Canon 24, effects | appendix comment | clear | `comment_clear_on_effects` |
| Canon 32, merit as promised reward | Apology | clear | `apology_clear_of_reward` |
| Canon 32, merit as worth | Apology | falls under | `apology_under_worth` |
| Canon 5, sin as contradiction to God | Apology, §§29–30 | falls under | `Sin.under_canon5_broad` |
| Canon 5, sin as needing consent | Apology, §§29–30 | clear | `clear_of_canon5_strict` |
| Canon 13, forgiveness needs certainty free of doubt from one's weakness | Formula (SD VII.70) | clear | `Assurance.formula_clear_of_canon13` |
| | Declaration §36 | clear | `declaration_clear_of_canon13` |
| Canon 16, infallible certainty of perseverance without revelation | Formula | open | `formula_open_on_canon16` |
| | Declaration §36 | open | `declaration_open_on_canon16` |

### Lutheran rejections against Catholic teaching

| Question | Catholic side | Result | Theorem |
|---|---|---|---|
| Inherent newness is the formal righteousness (SD III.47) | Trent | falls under | `Converse.trent_under_newness` |
| | Declaration | open | `declaration_open_on_newness` |
| Two parts, forgiveness and renewal (SD III.48) | Trent | clear | `trent_clear_of_two_parts` |
| | Declaration | open | `declaration_open_on_two_parts` |
| “Justify” means make righteous instead of absolve (Ep. III.15) | Trent, Annex | clear | `both_clear_of_instead` |
| “Justify” means more than absolve | Trent, Annex | falls under | `both_under_more` |
| Love is a merit of justification (SD III.45) | Trent | clear | `trent_clear_of_merit` |
| Love is a merit or a cause | Trent | falls under | `trent_under_merit_or_cause` |
| Love is a merit or a cause | Declaration §25 | open | `declaration_open_on_merit_or_cause` |
| Man begins conversion himself (Ep. II) | Trent | clear | `trent_clear_of_begins_alone` |
| Grace begins and nature helps (Ep. II) | Declaration §20 | clear | `consent_clear_of_nature` |
| | Trent | open | `trent_open_on_nature` |
| | Trent, chapter 1 read as naming what cooperates | falls under | `weakened_under_nature` |
| Works preserve righteousness (SD IV.35) | Declaration §38 | open | `declaration_open_on_preserving` |
| | canon 24, “before God” as acceptance | falls under | `before_god_under_preserving` |
| Perfect fulfilment merits life, “perfect” as sinless (Ep. II) | Trent | clear | `trent_clear_if_sinless` |
| “Perfect” as enough for this life | Trent | falls under | `trent_under_if_sufficient` |
| Desire is not sin (Ep. I), sin as needing consent | Trent, §30 | falls under | `under_notSin_strict` |
| Sin as contradiction to God | Trent, §30 | clear | `clear_of_notSin_broad` |

## What it comes to

- **One disagreement survives every reading tried, in both directions:** what
  makes a person righteous. The Formula falls under canon 10, Trent falls under
  SD III.47, and the two cannot both be held (`trent_excludes_formula`).
- **For each rejection tested against it, the Declaration or its Annex has a
  reading that is clear**, which fits §41. Often that is because it does not
  say: whether renewal is part of righteousness, whether love is a cause, in
  which sense righteousness is preserved. With “justify” and “sin” it depends on
  the sense of the word. The rejection about perfectly fulfilling the law was
  tested against Trent only.
- **The other results turn on one word or one construal.** Choosing is a matter
  of history and exegesis, which Lean does not settle.
- **The quarrel over sin is symmetrical.** With one sense of “sin” for both
  sides, exactly one of the two condemnations lands (`one_sense_one_side`). With
  each side keeping its own, neither does.

## Limits

- The arguments are short. What the models add is that each “open” and each
  “clear” can really be held; the work is in the premises.
- A selection of canons and rejections, not all of them. Of assurance of
  salvation canons 13 and 16 are tried, 14 and 15 are not. That the certainty of
  Epitome III.6 and the “certainty of faith” of Trent's chapter 9 are one is a
  premise (`certainty_clash_needs_same_sense`); given it, the two exclude each
  other (`certainty_clash`). §36's “concerned about his salvation” is read as
  doubt arising from one's weakness.
- §21 is taken to say what the Formula says about the will.
