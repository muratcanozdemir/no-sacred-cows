import Spinoza.Basic

namespace Spinoza

variable {W : World}

/-- P1, weak form: a substance is never a mode. "Priority" is not defined by
Spinoza, so it is not formalised. -/
theorem p1 {s t : W.Thing} (hs : Substance W s) : ¬ ModeOf W s t := by
  intro ⟨hne, hin, _⟩
  exact hne (hs.2.2.1 t hin).symm

/-- P2: distinct substances are not conceived through each other. -/
theorem p2 {s t : W.Thing} (hs : Substance W s) (ht : Substance W t) (hne : s ≠ t) :
    ¬ W.conceivedThrough s t ∧ ¬ W.conceivedThrough t s :=
  ⟨fun h => hne (hs.2.2.2 t h).symm, fun h => hne (ht.2.2.2 s h)⟩

/-- P3, for substances: neither of two distinct substances causes the other. -/
theorem p3 {s t : W.Thing} (a4 : CausalAxiom W) (ht : Substance W t) (hne : s ≠ t) :
    ¬ W.causes s t :=
  fun h => hne (ht.2.2.2 s (a4 s t h))

/-- P5 follows once the one-attribute premise is added. -/
theorem p5 (hd : AttrDiscernible W) (h1 : OneAttribute W) : NoSharedAttribute W := by
  intro s t a hs ht hsa hta
  apply hd s t hs ht
  intro b
  constructor
  · intro hsb
    have e : a = b := h1 s a b hs hsa hsb
    rw [← e]; exact hta
  · intro htb
    have e : a = b := h1 t a b ht hta htb
    rw [← e]; exact hsa

end Spinoza
