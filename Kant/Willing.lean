/-! The readings of the contradiction, stated in one language. What is willed is
the set of worlds that would satisfy it; two volitions contradict when no world
satisfies both. -/

namespace Kant.Willing

variable {W : Type}

def Contradicts (v u : W → Prop) : Prop := ¬ ∃ w, v w ∧ u w

/-- Each reading holds the universal law against more of what the agent wills:
the act; the act's success; and besides, what any rational will must want. So
they form a ladder, and whatever cannot be thought cannot be willed. -/
theorem ladder (law acts succeeds necessary : W → Prop) :
    (Contradicts law acts → Contradicts law fun w => acts w ∧ succeeds w) ∧
    (Contradicts law (fun w => acts w ∧ succeeds w) →
      Contradicts law fun w => (acts w ∧ succeeds w) ∧ necessary w) :=
  ⟨fun h ⟨w, l, a, _⟩ => h ⟨w, l, a⟩, fun h ⟨w, l, s, _⟩ => h ⟨w, l, s⟩⟩

/-- Neither step can be reversed. -/
theorem ladder_needs_content :
    ∃ law acts succeeds necessary : Fin 3 → Prop,
      ¬ Contradicts law acts ∧ Contradicts law (fun w => acts w ∧ succeeds w) ∧
      ∃ succeeds' : Fin 3 → Prop, ¬ Contradicts law (fun w => acts w ∧ succeeds' w) ∧
        Contradicts law fun w => (acts w ∧ succeeds' w) ∧ necessary w :=
  ⟨fun w => w = 0, fun _ => True, fun w => w = 1, fun w => w = 2,
    fun h => h ⟨0, rfl, trivial⟩,
    fun ⟨_, l, _, s⟩ => by subst l; exact absurd s (by decide),
    fun _ => True, fun h => h ⟨0, rfl, trivial, trivial⟩,
    fun ⟨_, l, _, n⟩ => by subst l; exact absurd n (by decide)⟩

/-- Who helps whom. -/
abbrev Help (A : Type) := A → A → Prop

/-- Kleingeld's egoist: never to help, and to be helped. No other purpose or
essential end is brought in; the want is part of the maxim. -/
theorem egoist {A : Type} (me : A) :
    Contradicts (fun h : Help A => ∀ a b, ¬ h a b)
      (fun h => (∀ b, ¬ h me b) ∧ ∃ a, h a me) :=
  fun ⟨_, law, _, a, ha⟩ => law a me ha

/-- Her own limit on the argument: one who will neither give nor take help wills
nothing the law denies. -/
theorem egoist_needs_the_want {A : Type} (me : A) :
    ¬ Contradicts (fun h : Help A => ∀ a b, ¬ h a b)
      (fun h => (∀ b, ¬ h me b) ∧ ∀ a, ¬ h a me) :=
  fun k => k ⟨fun _ _ => False, fun _ _ => id, fun _ => id, fun _ => id⟩

end Kant.Willing
