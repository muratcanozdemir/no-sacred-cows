/-! The explorer's table: the master argument over two situations and one thing,
with each of its three premises on or off. A proposition and `conceived` are
sets of situations; `d` says, for each situation, which propositions are
distinctly conceived there. `site/berkeley/test_lab.mjs` compares this with
`docs/berkeley/explorer/lab.js`. -/

def worlds : List Nat := [0, 1]
def props : List Nat := List.range 4
def holds (d w p : Nat) : Bool := d.testBit (4 * w + p)

def truthful (d : Nat) : Bool := worlds.all fun w => props.all fun p => !holds d w p || p.testBit w
def about (c d : Nat) : Bool := worlds.all fun w => props.all fun p => !holds d w p || c.testBit w
def conceivable (d : Nat) : Bool :=
  worlds.all fun w => props.all fun p => !p.testBit w || worlds.any fun v => holds d v p

/-- Is there a model of the chosen premises with the thing somewhere unconceived? -/
def unconceived (on : Nat) : Bool :=
  (List.range 4).any fun c => c != 3 && (List.range 256).any fun d =>
    (!on.testBit 0 || truthful d) && (!on.testBit 1 || about c d) && (!on.testBit 2 || conceivable d)

def bit (b : Bool) : String := if b then "1" else "0"

def main : IO Unit :=
  for on in List.range 8 do
    IO.println s!"{String.join ((List.range 3).map fun i => bit (on.testBit i))} {bit (unconceived on)}"

#eval main
