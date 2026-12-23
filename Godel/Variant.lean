import Godel.Basic

/-! # A variant without the collapse (after Anderson's emendation)

C. A. Anderson, "Some emendations of Gödel's ontological proof" (*Faith and
Philosophy* 7, 1990), is known here only from the Stanford Encyclopedia's
bibliography and from the other papers that cite it (second hand). The
definitions below are written from what is said of it: only half of A1, and
"Godlike" as having necessarily just the positive properties. They are this
repository's reconstruction and may differ from Anderson's in detail; nothing is
claimed about what Anderson proves.

The point: Scott's A1 (completeness: not positive means the negation is positive)
is what, with the rest, forces the modal collapse (`modal_collapse`). Without it,
the argument for a necessary Godlike being goes through, and there is a model in
which something is contingent. -/

namespace Godel
variable {W α : Type} (R : W → W → Prop) (P : W → Property W α → Prop)

/-- A1, one half only: a property and its negation are not both positive. -/
def A1a : Prop := ∀ w φ, P w (neg φ) → ¬ P w φ

/-- A4, other half: what is not positive is necessarily not positive. -/
def A4b : Prop := ∀ w φ, ¬ P w φ → ∀ v, R w v → ¬ P v φ

/-- Godlike: necessarily has exactly the positive properties. -/
def GA : Property W α := fun x w => ∀ φ, P w φ ↔ ∀ v, R w v → φ x v

/-- Essence: what is necessarily true of `x` is just what the essence entails. -/
def EssA (φ : Property W α) : Property W α :=
  fun x w => ∀ ψ : Property W α, (∀ v, R w v → ψ x v) ↔ Entails R w φ ψ

def NEA : Property W α := fun x w => ∀ φ, EssA R φ x w → ∀ v, R w v → ∃ y, φ y v

structure S5 : Prop where
  refl : ∀ w, R w w
  symm : ∀ w v, R w v → R v w
  trans : ∀ w v u, R w v → R v u → R w u

theorem positive_possible_a (a1 : A1a P) (a2 : A2 R P) (w : W) (φ : Property W α)
    (h : P w φ) : ∃ v, R w v ∧ ∃ x, φ x v := by
  refine Classical.byContradiction fun none => ?_
  have : Entails R w φ (neg φ) := fun v r x hx => absurd ⟨v, r, x, hx⟩ none
  exact a1 w φ (a2 w _ _ h this) h

theorem godlike_persists (s : S5 R) (a4 : A4 R P) (a4b : A4b R P) {x : α} {w v : W}
    (r : R w v) (g : GA R P x w) : GA R P x v := by
  intro φ
  constructor
  · intro p u ru
    have pw : P w φ := Classical.byContradiction fun n => a4b w φ n v r p
    exact (g φ).mp pw u (s.trans _ _ _ r ru)
  · intro h
    have pw : P w φ := (g φ).mpr fun u ru => h u (s.trans _ _ _ (s.symm _ _ r) ru)
    exact a4 w φ pw v r

theorem godlike_essence_a (s : S5 R) (a4 : A4 R P) (a4b : A4b R P) {x : α} {w : W}
    (g : GA R P x w) : EssA R (GA R P) x w := by
  intro ψ
  constructor
  · intro nec v r y gy
    have pw : P w ψ := (g ψ).mpr nec
    exact (gy ψ).mp (a4 w ψ pw v r) v (s.refl v)
  · intro e v r
    exact e v r x (godlike_persists R P s a4 a4b r g)

/-- Necessarily something is Godlike. -/
theorem necessarily_god_a (s : S5 R) (a1 : A1a P) (a2 : A2 R P) (a3 : ∀ w, P w (GA R P))
    (a4 : A4 R P) (a4b : A4b R P) (a5 : ∀ w, P w (NEA R)) (w : W) :
    ∀ u, R w u → ∃ x, GA R P x u := by
  have here : ∃ x, GA R P x w := by
    obtain ⟨v, r, x, gx⟩ := positive_possible_a R P a1 a2 w _ (a3 w)
    have ne : NEA R x v := ((gx _).mp (a5 v)) v (s.refl v)
    exact ne _ (godlike_essence_a R P s a4 a4b gx) w (s.symm _ _ r)
  obtain ⟨x, gx⟩ := here
  have ne : NEA R x w := ((gx _).mp (a5 w)) w (s.refl w)
  exact ne _ (godlike_essence_a R P s a4 a4b gx)

/-! ### No collapse -/

/-- Two worlds, one individual, and as positive just what it has in every world.
All the variant's axioms hold, and something is true at one world and false at
the other. -/
theorem no_collapse :
    ∃ (R : Bool → Bool → Prop) (P : Bool → Property Bool Unit → Prop),
      S5 R ∧ A1a P ∧ A2 R P ∧ (∀ w, P w (GA R P)) ∧ A4 R P ∧ A4b R P ∧
      (∀ w, P w (NEA R)) ∧ ∃ (p : Bool → Prop) (w : Bool), p w ∧ ∃ v, R w v ∧ ¬ p v := by
  refine ⟨fun _ _ => True, fun _ φ => ∀ v, φ () v, ⟨fun _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ _ _ => trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun w => w = true, true, rfl, false, trivial, by decide⟩
  · exact fun w φ h hp => h w (hp w)
  · exact fun w φ ψ hp e v => e v trivial () (hp v)
  · exact fun w v φ => ⟨fun h u _ => h u, fun h u => h u trivial⟩
  · exact fun _ _ h _ _ => h
  · exact fun _ _ h _ _ => h
  · intro w v φ e u _
    have := (e φ).mpr (fun _ _ _ h => h) u trivial
    exact ⟨(), this⟩

end Godel
