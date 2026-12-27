/-! Does baptism give the benefit, and does the benefit need the baptized person's faith?

Four sentences that each tradition's documents either assert or refuse:

* `Confers`: whoever is baptized and puts no obstacle in the way receives the benefit
  (Trent, session 7, canons on the sacraments in general VI–VIII: grace is conferred
  "through the act performed", not by "faith alone in the divine promise").
* `OnlyByFaith`: nobody receives the benefit without faith of their own (Luther, Small
  Catechism IV: "faith, which trusts such word of God in the water"; Augsburg IX).
* `InfantNoFaith`: infants have no faith of their own (Trent, baptism XIII: they "have not
  actual faith").
* an infant is baptized and puts no obstacle in the way.

Trent's canons on the sacraments, and on baptism, in the English of the page
papalencyclicals.net (translator not named). -/

namespace Baptism.Efficacy

/-- The frame: people, and what holds of them. -/
structure Frame where
  Person : Type
  baptized : Person → Prop
  infant : Person → Prop
  faith : Person → Prop
  obex : Person → Prop
  benefit : Person → Prop

/-- Trent, sacraments VI, VIII: grace is conferred on the baptized who do not "place an
obstacle thereunto". -/
def Confers (F : Frame) : Prop := ∀ x, F.baptized x → ¬ F.obex x → F.benefit x

/-- Small Catechism IV, 5: the water does it by "the word of God ... and faith, which trusts
such word". Read as: no benefit without the person's own faith. -/
def OnlyByFaith (F : Frame) : Prop := ∀ x, F.benefit x → F.faith x

/-- Trent baptism XIII: little children "have not actual faith". -/
def InfantNoFaith (F : Frame) : Prop := ∀ x, F.infant x → ¬ F.faith x

/-- An infant who is baptized and puts no obstacle in the way. Trent takes an obstacle to be
something one does; an infant does not. -/
def InfantClear (F : Frame) : Prop := ∃ x, F.infant x ∧ F.baptized x ∧ ¬ F.obex x

/-- The four together cannot hold. This is the problem each tradition answers differently. -/
theorem tetrad_inconsistent (F : Frame) (h1 : Confers F) (h2 : OnlyByFaith F)
    (h3 : InfantNoFaith F) (h4 : InfantClear F) : False := by
  obtain ⟨x, hi, hb, ho⟩ := h4
  exact h3 x hi (h2 x (h1 x hb ho))

/-- Any three of the four are jointly satisfiable. Every model is on one person. -/
private def one (b i f o c : Prop) : Frame :=
  { Person := Unit, baptized := fun _ => b, infant := fun _ => i, faith := fun _ => f,
    obex := fun _ => o, benefit := fun _ => c }

/-- Drop `OnlyByFaith` (Trent: grace is given through the act). -/
theorem drop_only_by_faith : ∃ F : Frame, Confers F ∧ InfantNoFaith F ∧ InfantClear F := by
  refine ⟨one True True False False True, ?_, ?_, ?_⟩
  · intro x hb ho; exact trivial
  · intro x hi hf; exact hf
  · exact ⟨(), trivial, trivial, id⟩

/-- Drop `InfantNoFaith`: infants have faith (Large Catechism, Baptism §55, reading "faith" as
Trent's canon does), or the faith of the Church counts as theirs. -/
theorem drop_infant_no_faith : ∃ F : Frame, Confers F ∧ OnlyByFaith F ∧ InfantClear F := by
  refine ⟨one True True True False True, ?_, ?_, ?_⟩
  · intro x hb ho; exact trivial
  · intro x hb; exact trivial
  · exact ⟨(), trivial, trivial, id⟩

/-- Drop `Confers` (Westminster XXVIII.5–6: "grace and salvation are not so inseparably
annexed" to baptism). -/
theorem drop_confers : ∃ F : Frame, OnlyByFaith F ∧ InfantNoFaith F ∧ InfantClear F := by
  refine ⟨one True True False False False, ?_, ?_, ?_⟩
  · intro x hb; exact hb
  · intro x hi hf; exact hf
  · exact ⟨(), trivial, trivial, id⟩

/-- Drop `InfantClear`: baptize no infants. The fourth way out, taken by the Second London
Baptist Confession 29.2. -/
theorem drop_infant_clear : ∃ F : Frame, Confers F ∧ OnlyByFaith F ∧ InfantNoFaith F := by
  refine ⟨one False True False False False, ?_, ?_, ?_⟩
  · intro x hb; exact hb.elim
  · intro x hb; exact hb
  · intro x hi hf; exact hf

/-- Cyprian, Epistle 58.5 (to Fidus, ANF numbering): sinners grown up are not kept from
baptism, so an infant, who has "not sinned, except" in Adam, is the less kept. Read as: an
obstacle is a sin of one's own, and an infant has none. Then no infant has an obstacle. -/
theorem infant_clear_if_obstacle_is_own_sin (F : Frame) (own : F.Person → Prop)
    (hobex : ∀ x, F.obex x → own x) (hinf : ∀ x, F.infant x → ¬ own x) :
    ∀ x, F.infant x → ¬ F.obex x :=
  fun x hi ho => hinf x hi (hobex x ho)

/-- The obstacle exit: if an infant may carry an obstacle (original sin read as a bar), then
`InfantClear` fails for every infant and the other three hold together. Whether sin is an
obstacle is a premise Trent does not grant; the point is that the exit exists. -/
theorem obex_exit : ∃ F : Frame, Confers F ∧ OnlyByFaith F ∧ InfantNoFaith F ∧
    (∃ x, F.infant x ∧ F.baptized x) ∧ ∀ x, F.infant x → F.baptized x → F.obex x := by
  refine ⟨one True True False True False, ?_, ?_, ?_, ⟨(), trivial, trivial⟩, ?_⟩
  · intro x hb ho; exact (ho trivial).elim
  · intro x hb; exact hb
  · intro x hi hf; exact hf
  · intro x _ _; exact trivial

/-! ### The fruit of a valid baptism when an obstacle remains -/

/-- Trent baptism VI presupposes that the baptized can lose grace; sacraments VI that grace
is given only to those who do not obstruct. Together: a baptism with an obstacle is valid
and without benefit. A named reading, since Trent does not say it in these words. -/
theorem obstructed_valid_no_benefit (F : Frame) (h : Confers F)
    (hneed : ∀ x, F.benefit x → ¬ F.obex x) :
    ∀ x, F.baptized x → (F.obex x ↔ ¬ F.benefit x) := by
  intro x hb
  constructor
  · intro ho hb'; exact hneed x hb' ho
  · intro hn; by_cases ho : F.obex x
    · exact ho
    · exact absurd (h x hb ho) hn

end Baptism.Efficacy
