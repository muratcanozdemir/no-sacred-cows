/-! The traditions as named bundles of premises, and where the bundles meet.

Each tradition is read from its own documents, listed in `literature.md`:
Catholic: Lateran IV ch. 1, Trent session 13 chapters 1, 3, 4 and canons 1–4, 8
(English, translator not named on the page). Lutheran: Augsburg Confession X,
Formula of Concord, Epitome VII and Solid Declaration VII. Reformed: Belgic
Confession 35, Heidelberg Catechism 76–79, Westminster Confession XXIX, Second
Helvetic Confession 21. Orthodox: the Confession of Dositheus, decree 17, and John of
Damascus, *Exact Exposition* IV.13. Memorialist: Zwingli's *Account of the Faith*
(1530) and the Second London Baptist Confession 30. The bundles are our reading of
those texts; each atom is a premise, and where two traditions use one word for
different things that is not decided here. -/

namespace Eucharist.Traditions

/-- The atoms the documents answer. -/
structure Doctrine where
  /-- The bread remains in substance and nature after the words
  (Epitome VII aff. 2; Westminster XXIX.5; Baptist 30.5; Heidelberg 78). -/
  breadRemains : Prop
  /-- The body of Christ is on the altar, truly and substantially (Trent canon 1;
  Epitome VII aff. 1; Dositheus 17), not only "to faith". -/
  bodyAtAltar : Prop
  /-- The body is received by the mouth (Trent canon 8; Epitome VII aff. 6; Dositheus 17),
  not "by the Spirit through faith" only (Belgic 35; Helvetic 21). -/
  receivedByMouth : Prop
  /-- Those without faith receive the body (Epitome VII aff. 7), or do not receive "the
  truth of the sacrament" (Belgic 35; Westminster XXIX.8). -/
  unbelieversReceiveBody : Prop
  /-- The presence lasts outside the use of the supper: in the reserved host (Trent canon
  4), against "the use" (Solid Declaration VII 108; Westminster XXIX.4). -/
  persistsAfterUse : Prop
  /-- The words are literally true of what is given: "this is my body", not "signifies"
  (Trent 13.1; Epitome VII aff. 2; Damascus IV.13), against Zwingli and Heidelberg 78. -/
  wordsLiteral : Prop
  /-- The supper gives the body to those who have faith, by the Spirit, and does not
  only recall it. Trent 13.2 and 13.8 (spiritual food); Epitome VII aff. 7; Damascus
  IV.13; Belgic 35; Calvin IV.17 ("the Spirit truly unites things separated by
  space"); Westminster XXIX.7. Against it Zwingli, *Account*: sacraments "are unable to
  bestow grace", and Christ's body is present "by the contemplation of faith". -/
  givesBodyToFaith : Prop

/-- Trent: conversion, the body on the altar by the mouth, lasting, the words literal.
Whether sinners receive the body (Trent 13.8, "sacramentally only") is not decided
here. -/
def Catholic (d : Doctrine) : Prop :=
  ¬ d.breadRemains ∧ d.bodyAtAltar ∧ d.receivedByMouth ∧ d.persistsAfterUse ∧ d.wordsLiteral ∧
    d.givesBodyToFaith

/-- Dositheus and Damascus: the bread changed, the body on the altar, received, taken by
the impious as well (decree 17), the words literal, and the reserved bread the body after the
use as before it. Dositheus says the word "transubstantiation" does not explain the manner. -/
def Orthodox (d : Doctrine) : Prop :=
  ¬ d.breadRemains ∧ d.bodyAtAltar ∧ d.receivedByMouth ∧ d.unbelieversReceiveBody ∧
    d.wordsLiteral ∧ d.givesBodyToFaith ∧ d.persistsAfterUse

/-- Epitome VII: the bread remains in the sacramental union, the body on the altar,
received by the mouth by all, only in the use, the words as they read. -/
def Lutheran (d : Doctrine) : Prop :=
  d.breadRemains ∧ d.bodyAtAltar ∧ d.receivedByMouth ∧ d.unbelieversReceiveBody ∧
    ¬ d.persistsAfterUse ∧ d.wordsLiteral ∧
    d.givesBodyToFaith

/-- Belgic 35, Heidelberg 76–79, Westminster XXIX, Helvetic 21: the bread remains, the
body is not "in, with, or under" the bread but is given to faith by the Spirit, not by
the mouth, not to unbelievers. Whether "the words are literally true" is exactly what
Heidelberg 78 denies ("in keeping with the nature and language of sacraments"). -/
def Reformed (d : Doctrine) : Prop :=
  d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧ ¬ d.unbelieversReceiveBody ∧
    ¬ d.persistsAfterUse ∧ ¬ d.wordsLiteral ∧
    d.givesBodyToFaith

/-- Zwingli, and the Baptist Confession 30.5–7 on the elements: the bread remains, the
words are figurative, the body is not given. Baptist 30.7 has the worthy receivers feed
on Christ "really and indeed, yet ... spiritually", which is closer to the Reformed
bundle; so only Zwingli is taken here and the Baptist bundle is
separate. -/
def Memorialist (d : Doctrine) : Prop :=
  d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧ ¬ d.wordsLiteral ∧
    ¬ d.givesBodyToFaith

/-- Methodist Articles XVI and XVIII: the bread is not changed, the body is given "only after a
heavenly and spiritual manner" and received by faith, so not on the altar, not by the mouth and
not by those without faith (the last is our reading of "the mean ... is faith"). Whether the
words are literal is not addressed. -/
def Wesleyan (d : Doctrine) : Prop :=
  d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧ ¬ d.unbelieversReceiveBody ∧
    d.givesBodyToFaith

/-- Second London Baptist Confession 30.4-8: the bread remains, the names are used
"figuratively", Christ is "not corporally or carnally, but spiritually present to the faith of
believers", who "really and indeed" feed on him; the ungodly cannot partake; reserving the
elements is contrary to the institution. -/
def Baptist (d : Doctrine) : Prop :=
  d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧ ¬ d.unbelieversReceiveBody ∧
    ¬ d.persistsAfterUse ∧ ¬ d.wordsLiteral ∧ d.givesBodyToFaith

/-- Each bundle is consistent: there is a doctrine that satisfies it. -/
theorem all_consistent :
    (∃ d, Catholic d) ∧ (∃ d, Orthodox d) ∧ (∃ d, Lutheran d) ∧ (∃ d, Reformed d) ∧
      (∃ d, Memorialist d) ∧ (∃ d, Wesleyan d) ∧ (∃ d, Baptist d) :=
  ⟨⟨⟨False, True, True, True, True, True, True⟩, id, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨⟨False, True, True, True, True, True, True⟩, id, trivial, trivial, trivial, trivial, trivial,
      trivial⟩,
    ⟨⟨True, True, True, True, False, True, True⟩, trivial, trivial, trivial, trivial, id,
      trivial, trivial⟩,
    ⟨⟨True, False, False, False, False, False, True⟩, trivial, id, id, id, id, id, trivial⟩,
    ⟨⟨True, False, False, True, True, False, False⟩, trivial, id, id, id, id⟩,
    ⟨⟨True, False, False, False, False, False, True⟩, trivial, id, id, id, trivial⟩,
    ⟨⟨True, False, False, False, False, False, True⟩, trivial, id, id, id, id, id, trivial⟩⟩

/-- On these atoms the Catholic and Orthodox bundles can both hold. -/
theorem catholic_orthodox_compatible : ∃ d, Catholic d ∧ Orthodox d :=
  ⟨⟨False, True, True, True, True, True, True⟩, ⟨id, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨id, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩

/-- Trent canon 2 against the Lutheran thesis: the bread. -/
theorem catholic_lutheran_clash (d : Doctrine) : Catholic d → Lutheran d → False :=
  fun c l => c.1 l.1

/-- Trent canon 4 against Solid Declaration VII 108: the presence outside the use. A
second clash between the same two bundles, independent of the bread. -/
theorem catholic_lutheran_persistence (d : Doctrine) (c : Catholic d) (l : Lutheran d) :
    d.persistsAfterUse ∧ ¬ d.persistsAfterUse :=
  ⟨c.2.2.2.1, l.2.2.2.2.1⟩

/-- The Lutheran and the Reformed share the bread, the confinement to the use and the
gift to faith. They differ on the body on the altar, the mouth, the unbelievers and the
literal words. -/
theorem lutheran_reformed_differ (d : Doctrine) (l : Lutheran d) (r : Reformed d) :
    d.bodyAtAltar ∧ ¬ d.bodyAtAltar ∧ d.receivedByMouth ∧ ¬ d.receivedByMouth ∧
      d.unbelieversReceiveBody ∧ ¬ d.unbelieversReceiveBody ∧ d.wordsLiteral ∧
      ¬ d.wordsLiteral :=
  ⟨l.2.1, r.2.1, l.2.2.1, r.2.2.1, l.2.2.2.1, r.2.2.2.1, l.2.2.2.2.2.1, r.2.2.2.2.2.1⟩

/-- Orthodox and Reformed part on the bread. -/
theorem orthodox_reformed_clash (d : Doctrine) : Orthodox d → Reformed d → False :=
  fun o r => o.1 r.1

/-- Lutheran and Orthodox part on the bread. -/
theorem lutheran_orthodox_clash (d : Doctrine) : Lutheran d → Orthodox d → False :=
  fun l o => o.1 l.1

/-- The Reformed and the memorialist, on these atoms, part on one thing only: whether the
supper gives the body to faith. -/
theorem reformed_memorialist_clash (d : Doctrine) : Reformed d → Memorialist d → False :=
  fun r m => m.2.2.2.2 r.2.2.2.2.2.2

/-- Without that atom the two can be held together. -/
theorem reformed_memorialist_compatible_without_gift :
    ∃ d : Doctrine, (d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧
        ¬ d.unbelieversReceiveBody ∧ ¬ d.persistsAfterUse ∧ ¬ d.wordsLiteral) ∧
      (d.breadRemains ∧ ¬ d.bodyAtAltar ∧ ¬ d.receivedByMouth ∧ ¬ d.wordsLiteral) :=
  ⟨⟨True, False, False, False, False, False, True⟩, ⟨trivial, id, id, id, id, id⟩,
    ⟨trivial, id, id, id⟩⟩

end Eucharist.Traditions
