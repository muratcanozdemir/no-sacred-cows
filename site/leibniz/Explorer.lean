/-! The explorer's table: six monads on a ring, each marked or not. A monad has
a twin if some turning or flipping of the ring that keeps every mark takes it
elsewhere. `site/leibniz/test_lab.mjs` compares this with
`docs/leibniz/explorer/lab.js`. -/

def moves : List (Nat → Nat) :=
  (List.range 6).map (fun k i => (i + k) % 6) ++ (List.range 6).map (fun k i => (k + 6 - i) % 6)

def keeps (marks : Nat) (s : Nat → Nat) : Bool :=
  (List.range 6).all fun i => marks.testBit i == marks.testBit (s i)

def twin (marks i : Nat) : Bool := moves.any fun s => keeps marks s && s i != i

def bits (p : Nat → Bool) : String := String.join ((List.range 6).map fun i => if p i then "1" else "0")

def main : IO Unit :=
  for marks in List.range 64 do
    IO.println s!"{bits marks.testBit} {bits (twin marks)}"

#eval main
