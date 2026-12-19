import Spinoza

/-! The explorer's premises, proved equal to the definitions in `Spinoza/`, and
then tabulated over every world it searches. `site/test_explorer.mjs` compares
the table with `docs/spinoza/lab.js`. -/

open Spinoza

/-- A world of the explorer: each substance is a set of attributes among three. -/
def finWorld (w : List (Fin 8)) : World where
  Thing := Fin w.length
  Attr := Fin 3
  isIn := Eq
  conceivedThrough := Eq
  causes := fun _ _ => False
  has := fun x a => (w[x].val).testBit a.val = true

theorem sub (w : List (Fin 8)) (x : (finWorld w).Thing) : Substance (finWorld w) x :=
  ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩

instance (w : List (Fin 8)) : DecidableEq (finWorld w).Thing :=
  inferInstanceAs (DecidableEq (Fin w.length))

abbrev H (w : List (Fin 8)) (x : Fin w.length) (a : Fin 3) : Prop := (w[x].val).testBit a.val = true

def D (w : List (Fin 8)) := decide (∀ s t : Fin w.length, (∀ a, H w s a ↔ H w t a) → s = t)
def O (w : List (Fin 8)) := decide (∀ (s : Fin w.length) a b, H w s a → H w s b → a = b)
def S (w : List (Fin 8)) := decide (∀ (s t : Fin w.length) a, H w s a → H w t a → ∀ b, H w s b ↔ H w t b)
def G (w : List (Fin 8)) := decide (∃ g : Fin w.length, ∀ a, H w g a)
def N (w : List (Fin 8)) := decide (∀ s t : Fin w.length, (∀ a, H w s a → H w t a) → ∀ a, H w t a → H w s a)
def E (w : List (Fin 8)) := decide (∀ s : Fin w.length, ∃ a, H w s a)
def P5 (w : List (Fin 8)) := decide (∀ (s t : Fin w.length) a, H w s a → H w t a → s = t)

theorem D_spec (w) : D w = true ↔ AttrDiscernible (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s t _ _ e => h s t e, fun h s t e => h s t (sub w s) (sub w t) e⟩
theorem O_spec (w) : O w = true ↔ OneAttribute (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s a b _ x y => h s a b x y, fun h s a b x y => h s a b (sub w s) x y⟩
theorem S_spec (w) : S w = true ↔ ShareOneShareAll (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s t a _ _ x y => h s t a x y, fun h s t a x y => h s t a (sub w s) (sub w t) x y⟩
theorem G_spec (w) : G w = true ↔ GodExists (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun ⟨g, h⟩ => ⟨g, sub w g, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩
theorem N_spec (w) : N w = true ↔ NoStrictInclusion (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s t _ _ x => h s t x, fun h s t x => h s t (sub w s) (sub w t) x⟩
theorem E_spec (w) : E w = true ↔ EveryHasAttr (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s _ => h s, fun h s => h s (sub w s)⟩
theorem P5_spec (w) : P5 w = true ↔ NoSharedAttribute (finWorld w) :=
  decide_eq_true_iff.trans
    ⟨fun h s t a _ _ x y => h s t a x y, fun h s t a x y => h s t a (sub w s) (sub w t) x y⟩

/-- Worlds of up to four substances, in non-decreasing order of attribute sets. -/
def worlds : Nat → Nat → List (List (Fin 8))
  | 0, _ => [[]]
  | k + 1, lo => [] :: (List.finRange 8).flatMap fun m =>
      if lo ≤ m.val then (worlds k m.val).map (m :: ·) else []

def bit (b : Bool) : String := if b then "1" else "0"

def row (w : List (Fin 8)) : String :=
  let world := ",".intercalate (w.map fun m => toString m.val)
  let bits := String.join
    [bit (D w), bit (O w), bit (S w), bit (G w), bit (N w), bit (E w), bit (P5 w)]
  s!"{world} {bits}"

def main : IO Unit := (worlds 4 0).forM fun w => IO.println (row w)

#eval main
