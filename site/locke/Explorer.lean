/-! The explorer's table: four claims about persons over the brave officer's three
stages, each on or off, with and without the general's recalling the flogging.
An identity `p` and a desert relation `a` are sets of the nine pairs.
`site/locke/test_lab.mjs` compares this with `docs/locke/explorer/lab.js`. -/

def stages : List Nat := [0, 1, 2]
def has (r x y : Nat) : Bool := r.testBit (3 * x + y)

def recalls (all : Bool) (x y : Nat) : Bool :=
  (x == 1 && y == 0) || (x == 2 && y == 1) || (all && x == 2 && y == 0)
def direct (all : Bool) (x y : Nat) : Bool := x == y || recalls all x y || recalls all y x

def countable (p : Nat) : Bool :=
  stages.all (fun x => has p x x) &&
  stages.all (fun x => stages.all fun y => !has p x y || has p y x) &&
  stages.all fun x => stages.all fun y => stages.all fun z =>
    !has p x y || !has p y z || has p x z

def sufficient (all : Bool) (p : Nat) : Bool :=
  stages.all fun x => stages.all fun y => !recalls all x y || has p x y

def onlyConscious (all : Bool) (a : Nat) : Bool :=
  stages.all fun x => stages.all fun y => !has a x y || direct all x y

/-- Is there an identity and a desert relation satisfying the chosen claims? -/
def consistent (all : Bool) (on : Nat) : Bool :=
  (List.range 512).any fun p =>
    (!on.testBit 0 || countable p) && (!on.testBit 1 || sufficient all p) &&
    (List.range 512).any fun a =>
      (!on.testBit 2 || a == p) && (!on.testBit 3 || onlyConscious all a)

def bit (b : Bool) : String := if b then "1" else "0"

def main : IO Unit :=
  for all in [false, true] do
    for on in List.range 16 do
      IO.println s!"{bit all} {String.join ((List.range 4).map fun i => bit (on.testBit i))} {bit (consistent all on)}"

#eval main
