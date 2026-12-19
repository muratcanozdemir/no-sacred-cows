/-! The explorer's table: four premises about two things: what shows contrivance, what is intelligent, what made what.
`site/paley/test_lab.mjs` compares this with `docs/paley/explorer/lab.js`. -/

def things : List Nat := [0, 1]
structure M where (f i k : Nat)
def models : List M :=
  (List.range 4).flatMap fun f => (List.range 4).flatMap fun i => (List.range 16).map fun k => ⟨f, i, k⟩
def made (m : M) (y x : Nat) : Bool := m.k.testBit (2 * y + x)
def by_ (m : M) (y x : Nat) : Bool := m.i.testBit y && made m y x
def premises : Nat := 4
def premise (i : Nat) (m : M) : Bool :=
  match i with
  | 0 => things.any m.f.testBit
  | 1 => things.all fun x => !m.f.testBit x || things.any fun y => by_ m y x
  | 2 => things.all fun y => !m.i.testBit y || m.f.testBit y
  | _ => things.all fun x => !by_ m x x && things.all fun y => !by_ m x y || !by_ m y x
def conclusions : Nat := 2
def conclusion (j : Nat) (m : M) : Bool :=
  match j with
  | 0 => things.any fun y => !m.f.testBit y && things.any fun x => m.f.testBit x && by_ m y x
  | _ => things.any fun y => things.all fun x => !m.f.testBit x || by_ m y x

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
