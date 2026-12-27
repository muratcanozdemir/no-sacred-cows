/-! The traditions as named bundles, and where they part.

Catholic: Trent, session 7 (canons on the sacraments in general, and on baptism), English of
papalencyclicals.net, translator not named. Lutheran: Augsburg Confession IX and Luther's
Small Catechism IV (Concordia, bookofconcord.org). Reformed: Heidelberg Catechism 69–74 and
Westminster Confession XXVIII (Westminster Confession as printed on the page read). Orthodox:
the Confession of Dositheus, decree 16 (Robert Young's English as on crivoice.org). Baptist: the Second
London Confession (1689) 28-29. Wesleyan: Methodist Article XVII. The bundles are our
reading; each atom is a premise, and where two traditions use one word for different things
nothing is identified here. -/

namespace Baptism.Traditions

structure Doctrine where
  /-- The benefit (forgiveness, new birth) is given through the act, to the one who puts no
  obstacle (Trent sacraments VI–VIII; Dositheus 16 "remission"). -/
  confersByAct : Prop
  /-- Baptism seals or signs what is promised; the gift is not tied to the act or to the
  moment (Westminster XXVIII.1, 5, 6; Heidelberg 72–73). -/
  signAndSeal : Prop
  /-- Baptism is necessary for salvation (Trent baptism V; Augsburg IX; Dositheus 16),
  against Westminster XXVIII.5. -/
  necessary : Prop
  /-- Infants are to be baptized (Trent XIII; Augsburg IX; Heidelberg 74; Westminster 28.4;
  Dositheus 16). -/
  infantsBaptized : Prop
  /-- An infant needs faith of its own for the benefit (the Small Catechism's "faith, which
  trusts such word" read as covering infants; Trent XIII and sacraments VIII deny it). -/
  infantNeedsOwnFaith : Prop
  /-- The faith of the Church or sponsors stands in for the infant's (Trent XIII "in the faith
  alone of the Church"; Dositheus 16, citing Justin and Augustine). -/
  faithOfChurchSuffices : Prop
  /-- A baptism by a heretic with the right intention is valid (Trent IV). -/
  hereticValid : Prop
  /-- In an emergency the lay baptizer must be Orthodox (Dositheus 16). -/
  layMustBeOrthodox : Prop
  /-- The baptism imprints an indelible character and is not repeated (Trent sacraments IX,
  baptism XI; Westminster 28.7). -/
  neverRepeated : Prop

def Catholic (d : Doctrine) : Prop :=
  d.confersByAct ∧ ¬ d.signAndSeal ∧ d.necessary ∧ d.infantsBaptized ∧
    ¬ d.infantNeedsOwnFaith ∧ d.faithOfChurchSuffices ∧ d.hereticValid ∧ d.neverRepeated

/-- Augsburg IX: baptism "offers" grace, is necessary, children are received into grace. The
Small Catechism makes faith the instrument. The Large Catechism, Holy Baptism, says that
without faith baptism profits nothing (§34) and that it is not the case that infants do not
believe (§55). Whether that faith is the "actual faith" which Trent XIII denies to infants is
an identification not made here, so `infantNeedsOwnFaith` is left open, as are
`faithOfChurchSuffices` and `hereticValid`. -/
def Lutheran (d : Doctrine) : Prop :=
  d.necessary ∧ d.infantsBaptized ∧ ¬ d.signAndSeal

def Reformed (d : Doctrine) : Prop :=
  d.signAndSeal ∧ ¬ d.confersByAct ∧ ¬ d.necessary ∧ d.infantsBaptized ∧ d.neverRepeated

/-- Dositheus 16: remission of original sin, necessary even for infants, by the faith of
those who bring them, the baptizer orthodox in emergency. Dositheus 15: the sacraments are not
bare signs and of necessity give grace to those who receive them. -/
def Orthodox (d : Doctrine) : Prop :=
  d.necessary ∧ d.infantsBaptized ∧ d.faithOfChurchSuffices ∧ d.layMustBeOrthodox ∧
    d.confersByAct ∧ ¬ d.signAndSeal

/-- Second London Confession 29.2: those who profess repentance and faith "are the only proper
subjects". Whether baptism confers, seals or is necessary is left open. -/
def Baptist (d : Doctrine) : Prop :=
  ¬ d.infantsBaptized

/-- Methodist Article XVII: "The Baptism of young children is to be retained in the Church."
The other Wesleyan baptism atoms are left open. -/
def Wesleyan (d : Doctrine) : Prop :=
  d.infantsBaptized

/-- Each bundle can be held, so that no clash below is empty. -/
theorem all_consistent :
    (∃ d, Catholic d) ∧ (∃ d, Lutheran d) ∧ (∃ d, Reformed d) ∧ (∃ d, Orthodox d) ∧
      (∃ d, Baptist d) ∧ (∃ d, Wesleyan d) :=
  ⟨⟨⟨True, False, True, True, False, True, True, False, True⟩,
      trivial, id, trivial, trivial, id, trivial, trivial, trivial⟩,
    ⟨⟨True, False, True, True, False, True, True, False, True⟩, trivial, trivial, id⟩,
    ⟨⟨False, True, False, True, False, False, True, False, True⟩,
      trivial, id, id, trivial, trivial⟩,
    ⟨⟨True, False, True, True, False, True, False, True, True⟩,
      trivial, trivial, trivial, trivial, trivial, id⟩,
    ⟨⟨False, True, False, False, False, False, True, False, True⟩, id⟩,
    ⟨⟨True, False, True, True, False, True, True, False, True⟩, trivial⟩⟩

/-- Infant baptism parts the Baptist from the Reformed: Confession 29.2 against
Westminster XXVIII.4. -/
theorem baptist_reformed_clash (d : Doctrine) : ¬ (Baptist d ∧ Reformed d) :=
  fun ⟨b, r⟩ => b r.2.2.2.1

/-- Catholic and Reformed disagree on whether baptism confers by the act. -/
theorem catholic_reformed_clash (d : Doctrine) : ¬ (Catholic d ∧ Reformed d) :=
  fun ⟨c, r⟩ => r.2.1 c.1

/-- Catholic and Orthodox disagree on heretic baptism only given a named identification:
Dositheus's proviso is about the lay emergency baptizer, Trent IV about baptism by heretics.
`ident` says an orthodox-only lay baptizer excludes heretical ones. -/
theorem catholic_orthodox_clash (d : Doctrine)
    (ident : d.layMustBeOrthodox → ¬ d.hereticValid) : ¬ (Catholic d ∧ Orthodox d) :=
  fun ⟨c, o⟩ => ident o.2.2.2.1 c.2.2.2.2.2.2.1

/-- Without `ident` they do not clash. -/
theorem catholic_orthodox_compatible_without_ident :
    ∃ d : Doctrine, Catholic d ∧ Orthodox d :=
  ⟨⟨True, False, True, True, False, True, True, True, True⟩,
    ⟨trivial, id, trivial, trivial, id, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, id⟩⟩

/-- Lutheran and Orthodox are compatible on every atom both settle. -/
theorem lutheran_orthodox_compatible : ∃ d : Doctrine, Lutheran d ∧ Orthodox d :=
  ⟨⟨True, False, True, True, True, True, False, True, False⟩, ⟨trivial, trivial, id⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, id⟩⟩

/-- Lutheran and Reformed disagree on necessity: Augsburg IX, Westminster XXVIII.5. -/
theorem lutheran_reformed_clash (d : Doctrine) : ¬ (Lutheran d ∧ Reformed d) :=
  fun ⟨l, r⟩ => r.2.2.1 l.1

/-- Reformed and Orthodox disagree on necessity as well. -/
theorem reformed_orthodox_clash (d : Doctrine) : ¬ (Reformed d ∧ Orthodox d) :=
  fun ⟨r, o⟩ => r.2.2.1 o.1

end Baptism.Traditions
