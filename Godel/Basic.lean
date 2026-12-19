/-! Gödel's ontological proof (manuscript of 1970), in Dana Scott's version.

Worlds `W` with access `R`; individuals `α`, ranged over whether or not they
exist at a world; a property is a `α → W → Prop`. `P w φ`: `φ` is positive at
`w`. The axioms are named premises, the logic of necessity too. -/

namespace Godel
variable {W α : Type} (R : W → W → Prop)

abbrev Property (W α : Type) := α → W → Prop
variable (P : W → Property W α → Prop)

def neg (φ : Property W α) : Property W α := fun x w => ¬ φ x w
def Entails (w : W) (φ ψ : Property W α) : Prop := ∀ v, R w v → ∀ x, φ x v → ψ x v

/-- A1: a property is positive just when its negation is not. -/
def A1 : Prop := ∀ w φ, P w (neg φ) ↔ ¬ P w φ
/-- A2: what a positive property necessarily entails is positive. -/
def A2 : Prop := ∀ w φ ψ, P w φ → Entails R w φ ψ → P w ψ
/-- Godlike: having every positive property. -/
def G : Property W α := fun x w => ∀ φ, P w φ → φ x w
/-- A3: being Godlike is positive. -/
def A3 : Prop := ∀ w, P w (G P)
/-- A4: positive properties are necessarily positive. -/
def A4 : Prop := ∀ w φ, P w φ → ∀ v, R w v → P v φ
/-- Scott's essence: had by `x`, and entailing all `x` has. -/
def Ess (φ : Property W α) : Property W α :=
  fun x w => φ x w ∧ ∀ ψ : Property W α, ψ x w → Entails R w φ ψ
/-- Necessary existence: each essence of `x` is necessarily instanced. -/
def NE : Property W α := fun x w => ∀ φ, Ess R φ x w → ∀ v, R w v → ∃ y, φ y v
/-- A5: necessary existence is positive. -/
def A5 : Prop := ∀ w, P w (NE R)

def Symmetric : Prop := ∀ w v, R w v → R v w

/-- **T1.** Positive properties are possibly instanced. -/
theorem positive_possible (a1 : A1 P) (a2 : A2 R P) (w : W) (φ : Property W α)
    (h : P w φ) : ∃ v, R w v ∧ ∃ x, φ x v := by
  refine Classical.byContradiction fun none => ?_
  have : Entails R w φ (neg φ) := fun v r x hx => absurd ⟨v, r, x, hx⟩ none
  exact (a1 w φ).mp (a2 w _ _ h this) h

/-- **T2.** Godlikeness is the essence of what has it. -/
theorem godlike_essence (a1 : A1 P) (a4 : A4 R P) (x : α) (w : W) (g : G P x w) :
    Ess R (G P) x w := by
  refine ⟨g, fun ψ hψ v r y hy => ?_⟩
  have pos : P w ψ := Classical.byContradiction fun n =>
    g _ ((a1 w ψ).mpr n) hψ
  exact hy ψ (a4 w ψ pos v r)

/-- **T3.** Necessarily something is Godlike. Symmetric access (the logic KB)
suffices; S5 is not needed. -/
theorem necessarily_god (a1 : A1 P) (a2 : A2 R P) (a3 : A3 P) (a4 : A4 R P)
    (a5 : A5 R P) (s : Symmetric R) (w : W) : ∀ u, R w u → ∃ x, G P x u := by
  have here : ∃ x, G (α := α) P x w := by
    obtain ⟨v, r, x, gx⟩ := positive_possible R P a1 a2 w _ (a3 w)
    have ne : NE R x v := gx _ (a5 v)
    exact ne _ (godlike_essence R P a1 a4 x v gx) w (s _ _ r)
  obtain ⟨x, gx⟩ := here
  exact (gx _ (a5 w)) _ (godlike_essence R P a1 a4 x w gx)

/-- **Sobel.** Whatever holds, holds necessarily. -/
theorem modal_collapse (a1 : A1 P) (a2 : A2 R P) (a3 : A3 P) (a4 : A4 R P)
    (a5 : A5 R P) (s : Symmetric R) (p : W → Prop) (w : W) (h : p w) :
    ∀ v, R w v → p v := by
  intro v r
  obtain ⟨u, ru, _⟩ := positive_possible R P a1 a2 w _ (a3 w)
  -- symmetry gives a successor of `u`, namely `w`
  obtain ⟨x, gx⟩ : ∃ x, G (α := α) P x w := by
    obtain ⟨t, rt, x, gx⟩ := positive_possible R P a1 a2 w _ (a3 w)
    exact (gx _ (a5 t)) _ (godlike_essence R P a1 a4 x t gx) w (s _ _ rt)
  obtain ⟨y, gy⟩ := necessarily_god R P a1 a2 a3 a4 a5 s w v r
  exact (godlike_essence R P a1 a4 x w gx).2 (fun _ w => p w) h v r y gy

/-- There is at most one Godlike being. -/
theorem at_most_one (a1 : A1 P) (x y : α) (w : W) (gx : G P x w) (gy : G P y w) :
    x = y := by
  have : P w (fun z _ => z = x) := Classical.byContradiction fun n =>
    gx _ ((a1 w _).mpr n) rfl
  exact (gy _ this).symm

/-! ### The axioms can all be true -/

theorem consistent : ∃ (R : Unit → Unit → Prop) (P : Unit → Property Unit Unit → Prop),
    A1 P ∧ A2 R P ∧ A3 P ∧ A4 R P ∧ A5 R P ∧ Symmetric R := by
  refine ⟨fun _ _ => True, fun _ φ => φ () (), fun _ _ => Iff.rfl,
    fun _ _ _ h e => e () trivial () h, fun _ _ h => h, fun _ _ h _ _ => h,
    fun _ _ e _ _ => ⟨(), e.1⟩, fun _ _ h => h⟩

/-- They do not say which being it is: over any individuals and one world, take
as positive whatever a chosen `d` has. `d` is then Godlike. -/
theorem any_individual_can_be_god (α : Type) (d : α) :
    ∃ (R : Unit → Unit → Prop) (P : Unit → Property Unit α → Prop),
      A1 P ∧ A2 R P ∧ A3 P ∧ A4 R P ∧ A5 R P ∧ Symmetric R ∧ G P d () := by
  refine ⟨fun _ _ => True, fun _ φ => φ d (), fun _ _ => Iff.rfl,
    fun _ _ _ h e => e () trivial d h, fun _ _ h => h, fun _ _ h _ _ => h,
    fun _ _ e _ _ => ⟨d, e.1⟩, fun _ _ h => h, fun _ h => h⟩

/-- Half of A1 is not idle. Let every property be positive: the other axioms
hold, and nothing is Godlike. -/
theorem needs_half_of_a1 :
    ∃ (R : Unit → Unit → Prop) (P : Unit → Property Unit Unit → Prop),
      A2 R P ∧ A3 P ∧ A4 R P ∧ A5 R P ∧ Symmetric R ∧ ¬ ∃ x, G P x () :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ => trivial, fun _ _ h => h,
    fun ⟨_, h⟩ => h (fun _ _ => False) trivial⟩

/-! ### The manuscript's own essence -/

/-- Gödel wrote the definition without "had by `x`". -/
def Ess' (φ : Property W α) : Property W α :=
  fun x w => ∀ ψ : Property W α, ψ x w → Entails R w φ ψ
def NE' : Property W α := fun x w => ∀ φ, Ess' R φ x w → ∀ v, R w v → ∃ y, φ y v

/-- **Benzmüller and Woltzenlogel Paleo.** Then the axioms are inconsistent: the
empty property is an essence of everything. -/
theorem manuscript_refutes_itself (a1 : A1 P) (a2 : A2 R P)
    (a5 : ∀ w, P w (NE' R)) (s : Symmetric R) (w : W) : False := by
  obtain ⟨v, r, x, ne⟩ := positive_possible R P a1 a2 w _ (a5 w)
  have empty : Ess' R (fun _ _ => False) x v := fun _ _ _ _ _ h => h.elim
  obtain ⟨_, h⟩ := ne _ empty w (s _ _ r)
  exact h

/-! ### What carries the weight -/

/-- Without worlds: if Godlikeness is positive, nothing positive is empty, and
what a positive property entails is positive, something is Godlike. -/
theorem short_proof {β : Type} (P : (β → Prop) → Prop)
    (g : P (fun x => ∀ φ, P φ → φ x))
    (empty : ¬ P (fun _ => False))
    (closed : ∀ φ ψ : β → Prop, P φ → (∀ x, φ x → ψ x) → P ψ) :
    ∃ x, ∀ φ, P φ → φ x :=
  Classical.byContradiction fun n => empty (closed _ _ g (fun x h => n ⟨x, h⟩))

/-- And whoever doubts that there is such a being has the same reason to doubt
that the property is positive. -/
theorem godlike_positive_needs_god {β : Type} (P : (β → Prop) → Prop)
    (empty : ¬ P (fun _ => False))
    (closed : ∀ φ ψ : β → Prop, P φ → (∀ x, φ x → ψ x) → P ψ)
    (none : ¬ ∃ x, ∀ φ, P φ → φ x) : ¬ P (fun x => ∀ φ, P φ → φ x) :=
  fun g => none (short_proof P g empty closed)

/-- The short premises leave the contingent contingent, so no collapse follows
from them. -/
theorem short_premises_not_collapse :
    ∃ (P : Bool → Property Bool Unit → Prop) (p : Bool → Prop),
      (∀ w, P w (G P)) ∧ (∀ w, ¬ P w (fun _ _ => False)) ∧
      (∀ w φ ψ, P w φ → Entails (fun _ _ => True) w φ ψ → P w ψ) ∧
      p true ∧ ¬ p false :=
  ⟨fun w φ => φ () w, fun w => w = true, fun _ _ h => h, fun _ h => h,
    fun w _ _ h e => e w trivial () h, rfl, by decide⟩

end Godel
