/-! The explorer's table: three premises about which of three things causes which.
`site/avicenna/test_lab.mjs` compares this with `docs/avicenna/explorer/lab.js`. -/

def things : List Nat := [0, 1, 2]
abbrev M := Nat
def models : List M := List.range 512
def c (m : M) (y x : Nat) : Bool := m.testBit (3 * y + x)
def possible (m : M) (x : Nat) : Bool := things.any fun y => c m y x
def chain (m : M) (y x : Nat) : Bool :=
  c m y x || (things.any fun a => c m y a && c m a x) ||
  things.any fun a => things.any fun b => c m y a && c m a b && c m b x
def premises : Nat := 3
def premise (i : Nat) (m : M) : Bool :=
  match i with
  | 0 => things.all fun x => !c m x x
  | 1 => !(things.any (possible m)) || things.any fun y => things.all fun x => !possible m x || c m y x
  | _ => things.all fun x => !chain m x x
def necessary (m : M) : List Nat := things.filter fun x => !possible m x
def conclusions : Nat := 2
def conclusion (j : Nat) (m : M) : Bool :=
  match j with
  | 0 => (necessary m).length ≥ 1
  | _ => (necessary m).length == 1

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
