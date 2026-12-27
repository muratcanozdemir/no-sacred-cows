/-! The explorer's table: for every choice of readings, whether each side falls
under each condemnation. `test_lab.mjs` compares this with
`docs/theology/justification/explorer/lab.js`. -/

def choices : Nat := 13

abbrev V := Nat → Bool

/-- variables, what the side says, what is condemned -/
structure Row where
  n : Nat
  doc : (Nat → Bool) → V → Bool
  cond : (Nat → Bool) → V → Bool

def formula (v : V) : Bool := v 3 && v 4 && !v 5 && v 0 && v 1 && v 2
def trent (v : V) : Bool := !v 3 && !v 4 && v 5 && v 1 && v 2
def declaration (c : Nat → Bool) (v : V) : Bool := v 0 && v 1 && v 2 && (!c 9 || !v 5)
def will (v : V) : Bool := v 0 && v 1 && !v 2 && !v 3 && v 4 && !v 5 && v 6
def growth (v : V) : Bool := !v 0 && (!v 2 || v 0) && (!v 3 || v 1) && v 1
def apology (v : V) : Bool := !v 0 && !v 4 && v 1 && v 2
def common (v : V) : Bool := v 0 && !v 1 && !v 2
def formulaA (v : V) : Bool := v 0 && v 1 && v 3 && (!v 1 || !v 2)
def declarationA (v : V) : Bool := v 0 && v 1 && (!v 1 || !v 2)
def sin (c : Nat → Bool) (v : V) : Bool := if c 5 then v 0 && v 1 else v 0

def rows : List Row := [
  ⟨6, fun _ => formula, fun _ v => v 3⟩,
  ⟨6, declaration, fun _ v => v 3⟩,
  ⟨6, fun _ => formula, fun c v => if c 0 then !v 2 else !v 5⟩,
  ⟨6, declaration, fun c v => if c 0 then !v 2 else !v 5⟩,
  ⟨7, fun _ => will, fun c v => v 0 && !v (if c 1 then 2 else 1)⟩,
  ⟨7, fun _ => will, fun c v => if c 2 then !v 3 || !v 4 || v 5 || v 6 else !v 3 && !v 4 && v 5 && v 6⟩,
  ⟨4, fun c v => growth v && (!c 10 || v 3), fun c v => !v (if c 3 then 3 else 2)⟩,
  ⟨6, fun _ => apology, fun c v => !v (if c 4 then 4 else 1)⟩,
  ⟨3, fun _ => common, sin⟩,
  ⟨6, fun _ => trent, fun _ v => v 5⟩,
  ⟨6, declaration, fun _ v => v 5⟩,
  ⟨6, fun _ => trent, fun _ v => v 4 && v 5⟩,
  ⟨6, declaration, fun _ v => v 4 && v 5⟩,
  ⟨2, fun _ v => v 0 && v 1, fun c v => if c 6 then v 1 else !v 0 && v 1⟩,
  ⟨2, fun _ v => !v 0 && v 1, fun c v => v 0 || (c 7 && v 1)⟩,
  ⟨2, fun _ v => !v 0, fun c v => v 0 || (c 7 && v 1)⟩,
  ⟨3, fun c v => v 0 && v 1 && (!c 12 || v 2), fun _ v => v 1 && !v 0⟩,
  ⟨3, fun _ v => v 0 && v 1 && !v 2, fun _ v => v 0 && v 1 && v 2⟩,
  ⟨3, fun c v => v 0 && v 1 && (!c 12 || v 2), fun _ v => v 0 && v 1 && v 2⟩,
  ⟨2, fun c v => (v 0 || v 1) && (!c 11 || v 0), fun _ v => v 0⟩,
  ⟨3, fun _ v => !v 0 && v 1 && v 2, fun c v => v (if c 8 then 1 else 0) && v 2⟩,
  ⟨3, fun _ => common, fun c v => !sin c v⟩,
  ⟨5, fun _ => formulaA, fun _ v => v 2⟩,
  ⟨5, fun _ => declarationA, fun _ v => v 2⟩,
  ⟨5, fun _ => formulaA, fun _ v => v 4⟩,
  ⟨5, fun _ => declarationA, fun _ v => v 4⟩]

def verdict (c : Nat → Bool) (r : Row) : String :=
  let ms := (List.range (2 ^ r.n)).filter fun m => r.doc c m.testBit
  if ms.isEmpty then "x"
  else if ms.all fun m => r.cond c m.testBit then "U"
  else if ms.all fun m => !r.cond c m.testBit then "C"
  else "O"

def main : IO Unit :=
  for on in List.range (2 ^ choices) do
    let shown := String.join ((List.range choices).map fun i => if on.testBit i then "1" else "0")
    IO.println s!"{shown} {String.join (rows.map (verdict on.testBit))}"

#eval main
