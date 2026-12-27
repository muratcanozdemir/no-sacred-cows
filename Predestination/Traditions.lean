/-! The traditions as named bundles, and where they part.

Catholic: Trent, session 6, chapters 12–13 and canons 3–6, 15–17 (English of papalencyclicals.net,
translator not named). Lutheran: Formula of Concord, Epitome XI (English, bookofconcord.org).
Reformed: Westminster Confession III and IX; Canons of Dort, Head I arts. 6–7, 15 and Head III/IV
art. 16 (English, CRC). Orthodox: Confession of Dositheus, decree 3 (English, crivoice.org). The
bundles are our reading; each atom is a premise, and where two traditions use a word for
different things nothing is identified here. No Arminian document could be read, so there is no
Arminian bundle. -/

namespace Predestination.Traditions

structure Doctrine where
  /-- Election is not because of foreseen faith or works (Westminster III.5; Dort I.6–7). -/
  unconditionalElection : Prop
  /-- Election or condemnation follows the foreseen right or wrong use of free will
  (Dositheus 3). -/
  foreseenFaithElection : Prop
  /-- God ordains "whatsoever comes to pass" (Westminster III.1). -/
  decreeFixesAll : Prop
  /-- Some are foreordained to everlasting death (Westminster III.3, 7; Dort I.15). -/
  reprobation : Prop
  /-- God wills that all be saved, in a sense that can fail (Dositheus 3; Formula XI.9). -/
  willsAllSaved : Prop
  /-- Since the fall the will has "wholly lost all ability of will to any spiritual good"
  (Westminster IX.3). -/
  willWhollyLost : Prop
  /-- Free will since Adam is not "lost and extinguished" (Trent 6 canon 5), and grace can be
  refused (canon 4). -/
  willSurvivesAndMayRefuse : Prop
  /-- The effectual call, not the creature's cooperation, settles that faith is had
  (Westminster X.1–2; Dort III/IV.16: grace "does not act ... as if they were blocks and stones").
  -/
  graceDecides : Prop
  /-- The grace of justification is had by the predestined alone, the others being "predestined
  unto evil" (Trent 6 canon 17, denied). -/
  predestinedToEvil : Prop
  /-- God's foreknowledge is not the cause of evil, but only limits it (Formula XI.3). -/
  foreknowledgeNotCause : Prop
  /-- Election is "a cause of their salvation" (Formula XI.4; Dort I.7). -/
  electionCauseOfSalvation : Prop

/-- Trent 6 canons 4, 5, 17: the will survives, may refuse, and nobody is predestined to evil. -/
def Catholic (d : Doctrine) : Prop :=
  d.willSurvivesAndMayRefuse ∧ ¬ d.predestinedToEvil

/-- Formula of Concord XI, affirmative theses: foreknowledge is not the cause of evil, election
is the cause of salvation, God is in earnest that all be saved (Epitome XI.2–4, 9). Solid
Declaration XI.87–88: God elects "out of pure mercy, without any merits", and there is no
"cause of God's election" in us, so election is not on foreseen faith. -/
def Lutheran (d : Doctrine) : Prop :=
  d.foreknowledgeNotCause ∧ d.electionCauseOfSalvation ∧ d.willsAllSaved ∧
    d.unconditionalElection ∧ ¬ d.foreseenFaithElection

/-- Westminster III, IX, X and Dort I. -/
def Reformed (d : Doctrine) : Prop :=
  d.unconditionalElection ∧ d.decreeFixesAll ∧ d.reprobation ∧ d.willWhollyLost ∧ d.graceDecides ∧
    d.electionCauseOfSalvation ∧ ¬ d.foreseenFaithElection

/-- Second London Baptist Confession 3.5-6 and 10.2: election "without any other thing in the
creature as a condition or cause". -/
def Baptist (d : Doctrine) : Prop :=
  d.unconditionalElection ∧ ¬ d.foreseenFaithElection

/-- Dositheus 3. -/
def Orthodox (d : Doctrine) : Prop :=
  d.foreseenFaithElection ∧ d.willsAllSaved ∧ d.willSurvivesAndMayRefuse ∧ ¬ d.unconditionalElection

/-- Each bundle can be held, so that no clash below is empty. -/
theorem all_consistent :
    (∃ d, Catholic d) ∧ (∃ d, Lutheran d) ∧ (∃ d, Reformed d) ∧ (∃ d, Baptist d) ∧
      (∃ d, Orthodox d) :=
  ⟨⟨⟨False, False, False, False, False, False, True, False, False, False, False⟩, trivial, id⟩,
    ⟨⟨True, False, False, False, True, False, False, False, False, True, True⟩,
      trivial, trivial, trivial, trivial, id⟩,
    ⟨⟨True, False, True, True, False, True, False, True, False, False, True⟩,
      trivial, trivial, trivial, trivial, trivial, trivial, id⟩,
    ⟨⟨True, False, False, False, False, False, False, False, False, False, False⟩, trivial, id⟩,
    ⟨⟨False, True, False, False, True, False, True, False, False, False, False⟩,
      trivial, trivial, trivial, id⟩⟩

/-- Reformed and Orthodox on the cause of election: Dositheus 3 and Westminster III.5. -/
theorem reformed_orthodox_clash (d : Doctrine) : ¬ (Reformed d ∧ Orthodox d) :=
  fun ⟨r, o⟩ => o.2.2.2 r.1

/-- Catholic and Reformed on the will since the fall: Trent canon 4–5 (the will survives and may
refuse) and Westminster IX.3 (wholly lost ability to spiritual good). They meet only under the
named identification `ident`: a will that may refuse grace has some ability to spiritual good.
Westminster IX.1 and IX.4 keep a natural liberty, and Trent canon 5 only denies that liberty is
"lost and extinguished", so without `ident` they do not meet. -/
theorem catholic_reformed_clash (d : Doctrine)
    (ident : d.willSurvivesAndMayRefuse → ¬ d.willWhollyLost) : ¬ (Catholic d ∧ Reformed d) :=
  fun ⟨c, r⟩ => ident c.1 r.2.2.2.1

/-- Without `ident` they are consistent. -/
theorem catholic_reformed_compatible_without_ident : ∃ d : Doctrine, Catholic d ∧ Reformed d :=
  ⟨⟨True, False, True, True, False, True, True, True, False, False, True⟩,
    ⟨trivial, id⟩, ⟨trivial, trivial, trivial, trivial, trivial, trivial, id⟩⟩

/-- Without the identification of "predestined unto evil" with "foreordained to everlasting
death", Trent canon 17 and Westminster III.3 do not meet: a doctrine with reprobation and without
predestination to evil, in which the Catholic and Reformed atoms on that point agree. -/
theorem canon17_westminster_compatible_without_ident :
    ∃ d : Doctrine, d.reprobation ∧ ¬ d.predestinedToEvil :=
  ⟨⟨False, False, False, True, False, False, False, False, False, False, False⟩, trivial, id⟩

/-- Lutheran and Orthodox agree on God's will to save all and part on the cause of election:
Solid Declaration XI.88 (no cause in us) and Dositheus 3 (the foreseen right use of free will). -/
theorem lutheran_orthodox_clash (d : Doctrine) : ¬ (Lutheran d ∧ Orthodox d) :=
  fun ⟨l, o⟩ => o.2.2.2 l.2.2.2.1

/-- Reformed and Lutheran are compatible on every atom both settle: both hold election
unconditional, the Reformed hold the decree fixes all and the Lutherans are silent on it. -/
theorem lutheran_reformed_compatible : ∃ d : Doctrine, Lutheran d ∧ Reformed d :=
  ⟨⟨True, False, True, True, True, True, False, True, False, True, True⟩,
    ⟨trivial, trivial, trivial, trivial, id⟩, ⟨trivial, trivial, trivial, trivial, trivial, trivial, id⟩⟩

end Predestination.Traditions
