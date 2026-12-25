import Godel.Basic

/-! # Anderson's variant: no collapse

C. A. Anderson, "Some emendations of Gödel's ontological proof" (*Faith and
Philosophy* 7, 1990), was not read. The definitions below follow D. Fuenmayor
and C. Benzmüller's Isabelle theory `AndersonProof` ("Types, Tableaus and
Gödel's God", *Archive of Formal Proofs*, 2017), which verifies the emendation
as presented in Fitting's textbook (pp. 169–171): only half of A1, "Godlike" as
having necessarily just the positive properties, and quantifiers over what
exists at a world (`ex x w`).

The point: Scott's A1 (completeness: not positive means the negation is positive)
is what, with the rest, forces the modal collapse (`modal_collapse`). Without it,
the argument for a necessary Godlike being goes through, and there is a model in
which something is contingent. -/

namespace Godel
variable {W α : Type} (R : W → W → Prop) (P : W → Property W α → Prop)
  (ex : α → W → Prop)

/-- A1, one half only: a property and its negation are not both positive. -/
def A1a : Prop := ∀ w φ, P w (neg φ) → ¬ P w φ

/-- Entailment over what exists: necessarily, every existing φ is ψ. -/
def EntailsA (w : W) (φ ψ : Property W α) : Prop :=
  ∀ v, R w v → ∀ x, ex x v → φ x v → ψ x v

/-- What a positive property so entails is positive. -/
def A2a : Prop := ∀ w φ ψ, P w φ → EntailsA R ex w φ ψ → P w ψ

/-- Godlike: necessarily has exactly the positive properties. -/
def GA : Property W α := fun x w => ∀ φ, P w φ ↔ ∀ v, R w v → φ x v

/-- Essence: what is necessarily true of `x` is just what the essence entails. -/
def EssA (φ : Property W α) : Property W α :=
  fun x w => ∀ ψ : Property W α, (∀ v, R w v → ψ x v) ↔ EntailsA R ex w φ ψ

/-- Necessary existence: every essence of `x` is necessarily exemplified. -/
def NEA : Property W α := fun x w => ∀ φ, EssA R ex φ x w → ∀ v, R w v → ∃ y, ex y v ∧ φ y v

structure S5 : Prop where
  refl : ∀ w, R w w
  symm : ∀ w v, R w v → R v w
  trans : ∀ w v u, R w v → R v u → R w u

/-- The other half of A4 needs no assuming: it follows by symmetry. -/
theorem not_positive_persists (s : S5 R) (a4 : A4 R P) {w v : W} {φ : Property W α}
    (n : ¬ P w φ) (r : R w v) : ¬ P v φ :=
  fun p => n (a4 v φ p w (s.symm _ _ r))

theorem positive_possible_a (a1 : A1a P) (a2 : A2a R P ex) (w : W) (φ : Property W α)
    (h : P w φ) : ∃ v, R w v ∧ ∃ x, ex x v ∧ φ x v := by
  refine Classical.byContradiction fun none => ?_
  have : EntailsA R ex w φ (neg φ) := fun v r x e hx => absurd ⟨v, r, x, e, hx⟩ none
  exact a1 w φ (a2 w _ _ h this) h

theorem godlike_persists (s : S5 R) (a4 : A4 R P) {x : α} {w v : W}
    (r : R w v) (g : GA R P x w) : GA R P x v := by
  intro φ
  constructor
  · intro p u ru
    have pw : P w φ := Classical.byContradiction fun n => not_positive_persists R P s a4 n r p
    exact (g φ).mp pw u (s.trans _ _ _ r ru)
  · intro h
    have pw : P w φ := (g φ).mpr fun u ru => h u (s.trans _ _ _ (s.symm _ _ r) ru)
    exact a4 w φ pw v r

theorem godlike_essence_a (s : S5 R) (a2 : A2a R P ex) (a3 : ∀ w, P w (GA R P))
    (a4 : A4 R P) {x : α} {w : W} (g : GA R P x w) : EssA R ex (GA R P) x w := by
  intro ψ
  constructor
  · intro nec v r y _ gy
    have pw : P w ψ := (g ψ).mpr nec
    exact (gy ψ).mp (a4 w ψ pw v r) v (s.refl v)
  · intro e
    exact (g ψ).mp (a2 w _ _ (a3 w) e)

/-- Necessarily some existing thing is Godlike. -/
theorem necessarily_god_a (s : S5 R) (a1 : A1a P) (a2 : A2a R P ex)
    (a3 : ∀ w, P w (GA R P)) (a4 : A4 R P) (a5 : ∀ w, P w (NEA R ex)) (w : W) :
    ∀ u, R w u → ∃ x, ex x u ∧ GA R P x u := by
  have here : ∃ x, GA R P x w := by
    obtain ⟨v, r, x, _, gx⟩ := positive_possible_a R P ex a1 a2 w _ (a3 w)
    have ne : NEA R ex x v := ((gx _).mp (a5 v)) v (s.refl v)
    obtain ⟨y, _, gy⟩ := ne _ (godlike_essence_a R P ex s a2 a3 a4 gx) w (s.symm _ _ r)
    exact ⟨y, gy⟩
  obtain ⟨x, gx⟩ := here
  have ne : NEA R ex x w := ((gx _).mp (a5 w)) w (s.refl w)
  exact ne _ (godlike_essence_a R P ex s a2 a3 a4 gx)

/-! ### No collapse -/

/-- Two worlds, one individual existing in both, and as positive just what it has
in every world. All the variant's axioms hold, and something is true at one world
and false at the other. -/
theorem no_collapse :
    ∃ (R : Bool → Bool → Prop) (P : Bool → Property Bool Unit → Prop)
      (ex : Unit → Bool → Prop),
      S5 R ∧ A1a P ∧ A2a R P ex ∧ (∀ w, P w (GA R P)) ∧ A4 R P ∧
      (∀ w, P w (NEA R ex)) ∧ ∃ (p : Bool → Prop) (w : Bool), p w ∧ ∃ v, R w v ∧ ¬ p v := by
  refine ⟨fun _ _ => True, fun _ φ => ∀ v, φ () v, fun _ _ => True,
    ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩, ?_, ?_, ?_, ?_, ?_,
    fun w => w = true, true, rfl, false, trivial, by decide⟩
  · exact fun w φ h hp => h w (hp w)
  · exact fun w φ ψ hp e v => e v trivial () trivial (hp v)
  · exact fun w v φ => ⟨fun h u _ => h u, fun h u => h u trivial⟩
  · exact fun _ _ h _ _ => h
  · intro w v φ e u _
    have := (e φ).mpr (fun _ _ _ _ h => h) u trivial
    exact ⟨(), trivial, this⟩

end Godel
