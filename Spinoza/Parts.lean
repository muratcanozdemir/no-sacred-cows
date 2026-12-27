import Spinoza.Theology

/-! P12, P13: indivisibility. -/

namespace Spinoza

variable (W : World)

/-- A division of w: something other than w is part of it. -/
def Divisible (partOf : W.Thing → W.Thing → Prop) (w : W.Thing) : Prop :=
  ∃ p, p ≠ w ∧ partOf p w

/-- A premise the text only touches on in P12 ("conceived without its parts"):
a whole is conceived through its parts. -/
def WholeThroughParts (partOf : W.Thing → W.Thing → Prop) : Prop :=
  ∀ p w, partOf p w → W.conceivedThrough w p

variable {W : World}

/-- The short proof: D3 and one premise. No P5, P7 or P11. -/
theorem indivisible_short {partOf : W.Thing → W.Thing → Prop}
    (h : WholeThroughParts W partOf) {s : W.Thing} (hs : Substance W s) :
    ¬ Divisible W partOf s :=
  fun ⟨p, hne, hp⟩ => hne (hs.2.2.2 p (h p s hp))

/-- First horn of P13: under monism no proper part is a substance. -/
theorem no_substantial_parts {g p : W.Thing} (mono : ∀ s, Substance W s → s = g)
    (hne : p ≠ g) : ¬ Substance W p :=
  fun hp => hne (mono p hp)

/-! Second horn: parts that are not substances. Take God's modes as parts. -/

def modesAsParts (M : Type) (p w : (creation M).Thing) : Prop := w = none ∧ p ≠ none

/-- God is divisible in a world that satisfies the other premises
(`creation_satisfies`), though not `WholeThroughParts`. -/
theorem god_divisible : Divisible (creation Unit) (modesAsParts Unit) none :=
  ⟨some (), Option.some_ne_none (), rfl, Option.some_ne_none ()⟩

end Spinoza
