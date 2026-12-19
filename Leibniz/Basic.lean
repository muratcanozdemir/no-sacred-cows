/-! *Monadology*: shared vocabulary.

Nothing is declared with `axiom`. A theorem lists what it assumes. -/

namespace Leibniz

/-- `f` applied `n` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

end Leibniz
