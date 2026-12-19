import Hume

/-! The explorer's three priors, computed from the definitions in `Hume/` and
tabulated over every past of up to six trials. `site/hume/test_lab.mjs` compares
the table with `docs/hume/lab.js`. -/

open Hume Hume.H4

def heads (r : List Bool) : Nat := r.count true

/-- The weight of one run under each prior. -/
def sequences (_ : List Bool) : Nat := 1
def proportions (r : List Bool) : Nat := weight r.length (heads r)
def uniform (r : List Bool) : Nat := if heads r = 0 ∨ heads r = r.length then 1 else 0

/-- The chances of success against failure next: the weights of the two ways the
past can go on. -/
def odds (w : List Bool → Nat) (past : List Bool) : Nat × Nat :=
  (w (past ++ [true]), w (past ++ [false]))

def show_ (r : List Bool) : String := String.join (r.map fun b => if b then "1" else "0")

def main : IO Unit := do
  for n in List.range 7 do
    for past in runs n do
      let row := [sequences, proportions, uniform].map fun w =>
        let (y, no) := odds w past
        s!"{y}:{no}"
      IO.println s!"{show_ past} {" ".intercalate row}"

#eval main
