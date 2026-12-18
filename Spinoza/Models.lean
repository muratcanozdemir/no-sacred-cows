import Spinoza.Basic

namespace Spinoza

/-! ### Leibniz's objection: substances with attributes {0,1} and {1,2} -/

def leibniz : World where
  Thing := Bool
  Attr := Fin 3
  isIn := Eq
  conceivedThrough := Eq
  causes := fun _ _ => False
  has := fun x a => a ≠ (if x then 0 else 2)

theorem leibniz_substance (x : leibniz.Thing) : Substance leibniz x :=
  ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩

theorem leibniz_discernible : AttrDiscernible leibniz := by
  intro s t _ _ h
  have h0 := h (0 : Fin 3)
  cases s <;> cases t
  · rfl
  · simp [leibniz] at h0
  · simp [leibniz] at h0
  · rfl

theorem leibniz_refutes_p5 : ¬ NoSharedAttribute leibniz := by
  intro h
  have e : false = true :=
    h false true (1 : Fin 3) (leibniz_substance _) (leibniz_substance _)
      (by show (1 : Fin 3) ≠ 2; decide) (by show (1 : Fin 3) ≠ 0; decide)
  exact Bool.noConfusion e

/-! ### Discernibility is needed too: two substances, one shared attribute -/

def twins : World where
  Thing := Bool
  Attr := Unit
  isIn := Eq
  conceivedThrough := Eq
  causes := fun _ _ => False
  has := fun _ _ => True

theorem twins_oneAttribute : OneAttribute twins := by
  intro _ a b _ _ _
  cases a; cases b; rfl

theorem twins_refutes_p5 : ¬ NoSharedAttribute twins := by
  intro h
  have sub : ∀ x : twins.Thing, Substance twins x :=
    fun _ => ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩
  have e : false = true := h false true () (sub _) (sub _) trivial trivial
  exact Bool.noConfusion e

/-! ### Consistency: both premises hold with two substances and a mode -/

inductive T | s | t | m
  deriving DecidableEq

def home : T → T
  | .s => .s
  | .t => .t
  | .m => .s

def model : World where
  Thing := T
  Attr := Bool
  isIn := fun x y => y = home x
  conceivedThrough := fun x y => y = home x
  causes := fun _ _ => False
  has := fun x a => (x = T.s ∧ a = true) ∨ (x = T.t ∧ a = false)

theorem model_s : Substance model T.s := ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩
theorem model_t : Substance model T.t := ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩
theorem model_mode : ModeOf model T.m T.s :=
  ⟨by show T.m ≠ T.s; decide, rfl, rfl⟩

theorem model_substances (x : model.Thing) (hx : Substance model x) :
    x = T.s ∨ x = T.t := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have e : T.m = T.s := hx.1
    cases e

theorem model_discernible : AttrDiscernible model := by
  intro x y hx hy h
  have h0 := h true
  rcases model_substances x hx with rfl | rfl <;>
    rcases model_substances y hy with rfl | rfl
  · rfl
  · simp [model] at h0
  · simp [model] at h0
  · rfl

theorem model_oneAttribute : OneAttribute model := by
  intro x a b _ ha hb
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp_all <;> rfl

end Spinoza
