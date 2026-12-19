/-! The explorer's table: four premises about two beings, what depends on what and where each exists.
`site/clarke/test_lab.mjs` compares this with `docs/clarke/explorer/lab.js`. -/

def things : List Nat := [0, 1]
structure M where (d e : Nat)
def models : List M := (List.range 16).flatMap fun d => (List.range 16).map fun e => ⟨d, e⟩
def dep (m : M) (y x : Nat) : Bool := m.d.testBit (2 * y + x)
def ex (m : M) (x w : Nat) : Bool := m.e.testBit (2 * x + w)
def indep (m : M) (x : Nat) : Bool := things.all fun y => !dep m y x
def nec (m : M) (x : Nat) : Bool := things.all (ex m x)
def premises : Nat := 4
def premise (i : Nat) (m : M) : Bool :=
  match i with
  | 0 => things.all (indep m) || things.any fun g => indep m g && things.all fun x => indep m x || dep m g x
  | 1 => things.all fun x => nec m x || things.any fun y => dep m y x
  | 2 => things.all fun x => things.all fun y => x == y || !indep m x || !indep m y ||
      things.any fun w => ex m x w && !ex m y w
  | _ => things.all fun w => things.any fun x => ex m x w
def conclusions : Nat := 3
def conclusion (j : Nat) (m : M) : Bool :=
  match j with
  | 0 => things.any (indep m)
  | 1 => (things.filter (indep m)).length ≤ 1
  | _ => things.any (nec m)

def bit (n i : Nat) : Bool := n.testBit i

/-- `1`: true in every model of the premises; `0`: not; `x`: they have none. -/
def answer (on : Nat) : String :=
  let ms := models.filter fun m => (List.range premises).all fun i => !bit on i || premise i m
  String.join <| (List.range conclusions).map fun j =>
    if ms.isEmpty then "x" else if ms.all (conclusion j) then "1" else "0"

def main : IO Unit :=
  for on in List.range (2 ^ premises) do
    let shown := String.join ((List.range premises).map fun i => if bit on i then "1" else "0")
    IO.println s!"{shown} {answer on}"

#eval main
