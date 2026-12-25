import Anselm.Basic

/-! # Proslogion V to XI and Reply X: whatever it is better to be than not to be

Latin: *Proslogion* V ("Tu es itaque iustus, verax, beatus, et quidquid melius est
esse quam non esse"), VI to XI, and *Responsio* X ("necesse est quo maius cogitari
non potest esse quidquid de divina essentia credi oportet"). Translation:
S. N. Deane (1903). -/

namespace Anselm

section Perfections
variable {α : Type} (G : α → α → Prop) (Perf : (α → Prop) → Prop)

/-- `y` has what `x` has among the perfections, and `P`. -/
def Adds (P : α → Prop) (x y : α) : Prop := (∀ Q, Perf Q → Q x → Q y) ∧ P y

/-- Having one more perfection, with the rest, is greater. -/
def Monotone : Prop := ∀ P x y, Perf P → ¬ P x → Adds Perf P x y → G y x

/-- It can be conceived: whatever lacks a perfection, there is something with it
and all else it had. This is where the perfections must fit together. -/
def Fits : Prop := ∀ P x, Perf P → ¬ P x → ∃ y, Adds Perf P x y

/-- Reply X: the unsurpassed has every perfection. -/
theorem has_every_perfection (m : Monotone G Perf) (f : Fits Perf) (x : α)
    (u : Unsurpassed G x) (P : α → Prop) (p : Perf P) : P x :=
  Classical.byContradiction fun np => by
    obtain ⟨y, hy⟩ := f P x p np
    exact u y (m P x y p np hy)

/-- The fit already says that the perfections can be had together: given anything
at all, some one thing has any two of them. So it cannot be assumed for perfections
that exclude each other; there it is false. -/
theorem fit_needs_compossible (f : Fits Perf) (P Q : α → Prop) (hp : Perf P) (hq : Perf Q)
    (x : α) : ∃ y, P y ∧ Q y := by
  obtain ⟨y, py⟩ : ∃ y, P y :=
    (Classical.em (P x)).elim (fun h => ⟨x, h⟩) (fun h => (f P x hp h).imp fun _ a => a.2)
  refine (Classical.em (Q y)).elim (fun h => ⟨y, py, h⟩) (fun h => ?_)
  obtain ⟨z, keeps, qz⟩ := f Q y hq h
  exact ⟨z, keeps P hp py, qz⟩

/-- Without the fit, the unsurpassed may lack a perfection: two perfections, `P`
and `Q`, that nothing has together; each thing has one, and neither is greater. -/
theorem perfection_needs_fit :
    ∃ (G : Bool → Bool → Prop) (Perf : (Bool → Prop) → Prop) (P : Bool → Prop),
      Monotone G Perf ∧ Conceivable G ∧ Perf P ∧ ∃ x, Unsurpassed G x ∧ ¬ P x := by
  refine ⟨fun _ _ => False,
    fun R => R = (fun x => x = true) ∨ R = (fun x => x = false), fun x => x = true,
    ?_, ⟨true, fun _ h => h⟩, Or.inl rfl, false, fun _ h => h, by simp⟩
  intro R x y hR _ ⟨inc, hy⟩
  rcases hR with rfl | rfl
  · have := inc (fun x => x = false) (Or.inr rfl)
    cases x <;> cases y <;> simp_all
  · have := inc (fun x => x = true) (Or.inl rfl)
    cases x <;> cases y <;> simp_all

end Perfections

/-! ### VIII: mercy and impassibility; IX to XI: justice and mercy -/

section Attributes
variable {α : Type} (Feels Relieves Merciful Impassible : α → Prop)

/-- VIII: mercy is a being moved by compassion: a perfection only if it is that. -/
def MercyIsCompassion : Prop := ∀ x, Merciful x ↔ Feels x
/-- VIII: impassible is not being moved. -/
def ImpassibleIsUnmoved : Prop := ∀ x, Impassible x ↔ ¬ Feels x
/-- VIII's answer: "misericors secundum nos": mercy is the relief the wretched
feel (the effect), not a feeling in the one who gives it. -/
def MercyIsEffect : Prop := ∀ x, Merciful x ↔ Relieves x

/-- Read as feeling, nothing is both. -/
theorem merciful_impassible_refutes (m : MercyIsCompassion Feels Merciful)
    (i : ImpassibleIsUnmoved Feels Impassible) (x : α) :
    ¬ (Merciful x ∧ Impassible x) :=
  fun ⟨a, b⟩ => (i x).1 b ((m x).1 a)

/-- Read as effect, both can be had. -/
theorem merciful_impassible_fit :
    ∃ (Feels Relieves Merciful Impassible : Unit → Prop),
      MercyIsEffect Relieves Merciful ∧ ImpassibleIsUnmoved Feels Impassible ∧
      ∃ x, Merciful x ∧ Impassible x :=
  ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => True,
    fun _ => Iff.rfl, fun _ => ⟨fun _ h => h, fun _ => trivial⟩, (), trivial, trivial⟩

end Attributes

section Justice
variable {α : Type} (Deserves : α → Prop) (Punished : α → Prop)

/-- Justice as desert: each is punished if and only if they deserve it. -/
def AsDesert : Prop := ∀ a, Punished a ↔ Deserves a

/-- IX: "quae iustitia est merenti mortem aeternam dare vitam sempiternam?" On
desert alone, sparing the wicked is unjust. -/
theorem sparing_refutes_desert (j : AsDesert Deserves Punished) (a : α)
    (d : Deserves a) (spared : ¬ Punished a) : False :=
  spared ((j a).2 d)

/-- "Iustum est, quia bonitati tuae condecens est": a second measure, what befits
the supremely good. Sparing can satisfy it without satisfying desert. -/
theorem fit_not_desert :
    ∃ (Deserves Punished Befits : Unit → Prop),
      Deserves () ∧ ¬ Punished () ∧ Befits () ∧ ¬ AsDesert Deserves Punished :=
  ⟨fun _ => True, fun _ => False, fun _ => True, trivial, fun h => h, trivial,
    fun j => (j ()).2 trivial⟩

/-- XI: Anselm admits that no reason is seen why of two equally wicked he spares
one and damns the other: "nulla ratione comprehendi potest". With justice as like
for like, that cannot be just. -/
theorem unlike_treatment_refutes_like (a b : α)
    (like : Deserves a ↔ Deserves b)
    (alike : (Deserves a ↔ Deserves b) → (Punished a ↔ Punished b))
    (pa : Punished a) (nb : ¬ Punished b) : False :=
  nb ((alike like).1 pa)

end Justice

end Anselm
