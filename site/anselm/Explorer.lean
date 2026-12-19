/-! The explorer's table: five premises about two things, which is greater, which is real and which is a land.
`site/anselm/test_lab.mjs` compares this with `docs/anselm/explorer/lab.js`. -/

def things : List Nat := [0, 1]
structure M where (g e k : Nat)
def models : List M :=
  (List.range 16).flatMap fun g => (List.range 4).flatMap fun e => (List.range 4).map fun k => ⟨g, e, k⟩
def gr (m : M) (y x : Nat) : Bool := m.g.testBit (2 * y + x)
def top (m : M) (x : Nat) : Bool := things.all fun y => !gr m y x
def best (m : M) (x : Nat) : Bool := m.k.testBit x && things.all fun y => !m.k.testBit y || !gr m y x
def premises : Nat := 5
def premise (i : Nat) (m : M) : Bool :=
  match i with
  | 0 => things.any (top m)
  | 1 => things.all fun x => !top m x || m.e.testBit x || things.any fun y => gr m y x
  | 2 => things.any (best m)
  | 3 => things.all fun x => !best m x || m.e.testBit x || things.any fun y => gr m y x
  | _ => things.all fun x => !m.k.testBit x || things.all fun y => !gr m y x || m.k.testBit y
def conclusions : Nat := 2
def conclusion (j : Nat) (m : M) : Bool :=
  match j with
  | 0 => things.any fun x => top m x && m.e.testBit x
  | _ => things.any fun x => best m x && m.e.testBit x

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
