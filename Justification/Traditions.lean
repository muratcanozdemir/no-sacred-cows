/-! The traditions as named bundles on justification, and where they part.

Catholic: Trent session 6 (Latin, as in `literature.md`). Lutheran: *Augsburg Confession* IV, XII,
*Apology* IV, *Formula of Concord* Epitome II, III, IV.19, XI and Solid Declaration III, IV, VII.
Reformed: the Westminster Confession IX, X, XI, XIV, XVI, XVII, XVIII (the OPC page, no
translator named); Heidelberg, Dort, Calvin and the Belgic Confession could not be read.
Orthodox: the Confession of Dositheus, decrees 3, 9, 13, 14 and 16 (Robertson's 1899 English,
adapted by Bratcher, on crivoice.org), and Jeremias II's *Answers* to the Tübingen Lutherans
(Mastrantonis's selection). Wesleyan: Wesley, sermons 1, 5, 6, 10, 11, 43 and 58 (Wesley
Center's transcription of Jackson's 1872 edition); the Methodist Articles could not be read.

The bundles are our reading. A bundle lists only what the tradition's documents say; what they
do not say is left open, so two bundles are compatible when no listed atom is denied by the
other. Each atom is a premise. Where two traditions use one word for different things (`forensic`
of Wesley and of Westminster, `canFall` of Trent and of Dositheus) the identification is ours and
stated at the atom. -/

namespace Justification.Traditions

structure Doctrine where
  /-- Justification is God's acquittal or reckoning of the sinner righteous, not the making of
  the sinner righteous (Westminster XI.1 "not by infusing righteousness"; Wesley 5 II.5 "pardon,
  the forgiveness of sins"; Trent VI.7 and canons 10–11 deny it). -/
  forensic : Prop
  /-- Faith alone is the instrument or condition by which justification is received
  (Westminster XI.2; Wesley 43 III.1 "the only condition of justification"; Augsburg IV;
  Trent canon 9, Dositheus 13 and Jeremias deny it). -/
  faithAlone : Prop
  /-- The good works of the justified truly merit, through God's promise, an increase of grace
  and eternal life (Trent VI.16, canons 24 and 32; Dositheus 13 "meriting, through the Divine
  promises"; Westminster XVI.5 denies). -/
  meritAfter : Prop
  /-- In conversion the will contributes nothing and is passive until quickened (Westminster
  IX.3, X.2 "altogether passive"; Formula, Epitome II; Trent canon 4, Dositheus 14 and Wesley
  43 I.2 deny it). -/
  willPassive : Prop
  /-- A person once justified can lose that state, finally (Trent canon 23; Dositheus 16 on the
  apostate "receives again" adoption; Wesley 1 II.4 "not from the possibility of falling away";
  Westminster XI.5, XVII.1 deny it). -/
  canFall : Prop
  /-- A believer can be certain, by faith and without special revelation, that they are in the
  state of grace (Westminster XVIII.1–2 "infallible assurance of faith"; Wesley 11 V.4; Trent
  VI.9 and canon 16 deny it). -/
  certainOfGrace : Prop
  /-- Assurance belongs to the essence of faith (Wesley 43 II.3 "this faith necessarily implies
  an assurance"; Westminster XVIII.3 denies it). -/
  assuranceOfEssence : Prop

/-- The one link between two atoms that is not a bundle: if assurance belongs to the essence of
faith, then a believer can be certain of grace. A premise, used only where stated. -/
def EssenceGivesCertain (d : Doctrine) : Prop := d.assuranceOfEssence → d.certainOfGrace

/-- Trent VI.7 (justification includes renewal), canon 9 (faith alone), canons 24 and 32
(works merit), canon 4 (the will can dissent), canon 23 (loss), chapter 9 and canon 16 (no
certainty of faith without revelation). -/
def Catholic (d : Doctrine) : Prop :=
  ¬ d.forensic ∧ ¬ d.faithAlone ∧ d.meritAfter ∧ ¬ d.willPassive ∧ d.canFall ∧ ¬ d.certainOfGrace

/-- Augsburg IV, Apology IV, Formula Epitome II–III. Augsburg XII.7 condemns those who deny
that the justified can lose the Holy Spirit, and Epitome IV.19 that faith is not lost by wilful
sin, so `canFall`; Epitome XI.12 and III.6 have the believer know assuredly, so `certainOfGrace`.
Merit as worth is denied by the Apology. -/
def Lutheran (d : Doctrine) : Prop :=
  d.forensic ∧ d.faithAlone ∧ ¬ d.meritAfter ∧ d.willPassive ∧ d.canFall ∧ d.certainOfGrace

/-- Westminster IX–XVIII. -/
def Reformed (d : Doctrine) : Prop :=
  d.forensic ∧ d.faithAlone ∧ ¬ d.meritAfter ∧ d.willPassive ∧ ¬ d.canFall ∧
    d.certainOfGrace ∧ ¬ d.assuranceOfEssence

/-- Dositheus 13: not by faith alone but by faith that works by love, and works merit;
decrees 3 and 14: the will can refuse or cooperate; decree 16: adoption lost and restored by
penance. Imputation is not discussed in the texts read (decree 13 rejects faith as the hand
that applies Christ's righteousness, which we do not take as the denial of `forensic`), and
assurance is not addressed. -/
def Orthodox (d : Doctrine) : Prop :=
  ¬ d.faithAlone ∧ d.meritAfter ∧ ¬ d.willPassive ∧ d.canFall

/-- Wesley's sermons 1, 5, 6, 10, 11, 43. The Methodist Articles on works were not read, so
`meritAfter` is left open. -/
def Wesleyan (d : Doctrine) : Prop :=
  d.forensic ∧ d.faithAlone ∧ ¬ d.willPassive ∧ d.canFall ∧ d.certainOfGrace ∧
    d.assuranceOfEssence

/-- Second London Baptist Confession (1689) 9.3, 10.2, 11.1-2, 16.5, 17.1, 18.2-3: on these
atoms it says what Westminster says. -/
def Baptist (d : Doctrine) : Prop :=
  d.forensic ∧ d.faithAlone ∧ ¬ d.meritAfter ∧ d.willPassive ∧ ¬ d.canFall ∧
    d.certainOfGrace ∧ ¬ d.assuranceOfEssence

/-- Each bundle can be held, so that no clash below is empty. -/
theorem all_consistent :
    (∃ d, Catholic d) ∧ (∃ d, Lutheran d) ∧ (∃ d, Reformed d) ∧ (∃ d, Orthodox d) ∧
      (∃ d, Wesleyan d) ∧ (∃ d, Baptist d) :=
  ⟨⟨⟨False, False, True, False, True, False, False⟩, by simp [Catholic]⟩,
    ⟨⟨True, True, False, True, True, True, False⟩, by simp [Lutheran]⟩,
    ⟨⟨True, True, False, True, False, True, False⟩, by simp [Reformed]⟩,
    ⟨⟨False, False, True, False, True, False, False⟩, by simp [Orthodox]⟩,
    ⟨⟨True, True, False, False, True, True, True⟩, by simp [Wesleyan]⟩,
    ⟨⟨True, True, False, True, False, True, False⟩, by simp [Baptist]⟩⟩

/-! ### Pairs that clash -/

theorem catholic_lutheran_clash (d : Doctrine) : ¬ (Catholic d ∧ Lutheran d) := by
  simp only [Catholic, Lutheran]; grind

theorem catholic_reformed_clash (d : Doctrine) : ¬ (Catholic d ∧ Reformed d) := by
  simp only [Catholic, Reformed]; grind

theorem catholic_wesleyan_clash (d : Doctrine) : ¬ (Catholic d ∧ Wesleyan d) := by
  simp only [Catholic, Wesleyan]; grind

theorem lutheran_orthodox_clash (d : Doctrine) : ¬ (Lutheran d ∧ Orthodox d) := by
  simp only [Lutheran, Orthodox]; grind

theorem reformed_orthodox_clash (d : Doctrine) : ¬ (Reformed d ∧ Orthodox d) := by
  simp only [Reformed, Orthodox]; grind

theorem reformed_wesleyan_clash (d : Doctrine) : ¬ (Reformed d ∧ Wesleyan d) := by
  simp only [Reformed, Wesleyan]; grind

theorem lutheran_wesleyan_clash (d : Doctrine) : ¬ (Lutheran d ∧ Wesleyan d) := by
  simp only [Lutheran, Wesleyan]; grind

theorem orthodox_wesleyan_clash (d : Doctrine) : ¬ (Orthodox d ∧ Wesleyan d) := by
  simp only [Orthodox, Wesleyan]; grind

/-- Reformed and Wesleyan part on three atoms, any one of which is enough. -/
theorem reformed_wesleyan_on_will (d : Doctrine) : Reformed d → Wesleyan d → False :=
  fun r w => w.2.2.1 r.2.2.2.1

theorem reformed_wesleyan_on_fall (d : Doctrine) : Reformed d → Wesleyan d → False :=
  fun r w => r.2.2.2.2.1 w.2.2.2.1

/-- The third atom: Westminster says assurance is not of the essence of faith, Wesley that
it is. -/
theorem reformed_wesleyan_on_essence (d : Doctrine) : Reformed d → Wesleyan d → False :=
  fun r w => r.2.2.2.2.2.2 w.2.2.2.2.2

/-- The Lutheran bundle clashes with Wesley's on one atom only, the will. -/
theorem lutheran_wesleyan_only_will (d : Doctrine) (l : Lutheran d) (w : Wesleyan d) : False :=
  w.2.2.1 l.2.2.2.1

/-! ### Pairs that can be held together -/

/-- Without the will, the Lutheran and Wesleyan bundles can be held together. -/
theorem lutheran_wesleyan_compatible_without_will :
    ∃ d : Doctrine, (d.forensic ∧ d.faithAlone ∧ ¬ d.meritAfter ∧ d.canFall ∧ d.certainOfGrace) ∧
      (d.forensic ∧ d.faithAlone ∧ d.canFall ∧ d.certainOfGrace ∧ d.assuranceOfEssence) :=
  ⟨⟨True, True, False, False, True, True, True⟩, by simp⟩

/-- Trent and Dositheus agree on every atom both settle. -/
theorem catholic_orthodox_compatible : ∃ d : Doctrine, Catholic d ∧ Orthodox d :=
  ⟨⟨False, False, True, False, True, False, False⟩, by simp [Catholic], by simp [Orthodox]⟩

/-- Lutheran and Reformed part on loss of grace: Augsburg XII.7 against Westminster XI.5,
XVII.1. -/
theorem lutheran_reformed_clash (d : Doctrine) : ¬ (Lutheran d ∧ Reformed d) := by
  simp only [Lutheran, Reformed]; grind

/-- Wesley leaves merit open, so the one thing keeping him from Dositheus is faith alone. -/
theorem orthodox_wesleyan_only_faith (d : Doctrine) (o : Orthodox d) (w : Wesleyan d) : False :=
  o.1 w.2.1

/-- Dropping `faithAlone` from the Orthodox bundle, what is left can be held with the
whole Wesleyan bundle, less Wesley's faith alone. -/
theorem orthodox_wesleyan_compatible_without_faith_alone :
    ∃ d : Doctrine, (d.meritAfter ∧ ¬ d.willPassive ∧ d.canFall) ∧
      (d.forensic ∧ ¬ d.willPassive ∧ d.canFall ∧ d.certainOfGrace ∧ d.assuranceOfEssence) :=
  ⟨⟨True, True, True, False, True, True, True⟩, by simp⟩

end Justification.Traditions
