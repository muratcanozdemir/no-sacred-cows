# Predestination and free will: first results

Four questions, tried on the texts in `literature.md`, which are primary only. Each result is only
as good as the way the sentences are put into Lean, and no theologian has reviewed it.

### Does God's foreknowledge make the future necessary? (`Predestination/Foreknowledge.lean`)

| Question | Result | Theorem |
|---|---|---|
| Infallible foreknowledge, fixed beforehand (Boethius V.3; Aquinas I q.14 a.13 obj. 2) | the event is necessary now | `fatalism_from_hard_foreknowledge` |
| Infallible foreknowledge, not fixed beforehand (Boethius V.6) | consistent with an open alternative | `foreknowledge_not_hard` |
| God's knowing as a seeing of the present (Aquinas, Boethius) | infallible, complete, not fixed beforehand | `eternal_seeing_is_factive_complete_and_soft` |
| The two necessities | the necessity of the consequence always, of the event only with a fixed foreknowledge | `conditional_necessity_needs_hard_fact` |

**Verdict: needs a premise.** The argument goes through exactly if foreknowledge is a fact fixed
before the act. Aquinas and Boethius deny that; the models show the denial is consistent.

### Can the decree fix everything and the will be free? (`Predestination/Sovereignty.lean`)

| Question | Result | Theorem |
|---|---|---|
| The decree fixes every act (Westminster III.1) | no one could do otherwise, the decree being as it is | `decree_excludes_open_under_decree` |
| And the act is within the creature's power (IX.1) | consistent | `decree_with_voluntary_act` |
| And the creature can refuse in its nature's power (Trent canon 4) | consistent | `refusal_in_power_not_in_decree` |
| God ordains all, and is not the author of sin | consistent exactly if ordaining is not proper causing | `decree_does_not_settle_authorship` |

**Verdict: needs a premise.** Trent's canon 4 and Westminster's chapters III and IX agree if
“can refuse” is a power of the creature's nature that the decree does not remove.

### Who is elected, and why? (`Predestination/Election.lean`)

| Question | Result | Theorem |
|---|---|---|
| God wills all saved; His will comes about; some are lost | cannot all hold | `triad_inconsistent` |
| The will that comes about is for the elect only (Westminster, Dort) | consistent | `exit_will_of_decree_only` |
| The will to save depends on the creature (Dositheus 3) | consistent | `exit_will_conditional` |
| No one lost | consistent, taken by no text read | `exit_all_saved` |
| Election because of faith (Dositheus), faith because of election (Dort), explanation asymmetric | cannot both hold of the same facts | `election_order_needs_different_faith` |

**Verdict: needs a premise.**

### Where the traditions part (`Predestination/Traditions.lean`)

The bundles are our reading. Reformed and Orthodox cannot both hold (`reformed_orthodox_clash`):
Dositheus 3 says election follows the foreseen use of free will, Westminster III.5 that it does
not. Catholic and Reformed meet only given the identification that a will that may refuse has
some ability to spiritual good (`catholic_reformed_clash`,
`catholic_reformed_compatible_without_ident`). Trent canon 17 and Westminster III.3, 7 meet only
if “predestined unto evil” is “foreordained to death for sin”
(`canon17_westminster_compatible_without_ident`). Lutheran is consistent with Reformed, since both hold election unconditional (Solid
Declaration XI.87–88), and clashes with Orthodox on that atom (`lutheran_orthodox_clash`). There is no Arminian bundle.

## Limits

No Arminian document was read, nor Molina, Luther's *Bondage of the Will*, Calvin or Augustine on
grace; no Latin, Greek or German was. The models say nothing of the will of precept against the
will of decree beyond what is named, of limited atonement, of perseverance, or of middle
knowledge.
