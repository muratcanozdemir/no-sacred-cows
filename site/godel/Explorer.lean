/-! The explorer's table: Gödel's axioms over one individual and one or two worlds; `p` is the set of positive properties.
`site/godel/test_lab.mjs` compares this with `docs/godel/explorer/lab.js`. -/

structure M where (n p : Nat)
def models : List M := (List.range 4).map (⟨1, ·⟩) ++ (List.range 16).map (⟨2, ·⟩)
/-- A property of the one individual is the set of worlds where it has it. -/
def props (m : M) : List Nat := List.range (2 ^ m.n)
def worlds (m : M) : List Nat := List.range m.n
def all_ (m : M) : Nat := 2 ^ m.n - 1
/-- Rigid: positive everywhere or nowhere. Bit `φ` of `p`. -/
def pos (m : M) (φ : Nat) : Bool := m.p.testBit φ
def has (φ w : Nat) : Bool := φ.testBit w
def entails (m : M) (φ ψ : Nat) : Bool := (worlds m).all fun v => !has φ v || has ψ v
def godlike (m : M) (w : Nat) : Bool := (props m).all fun φ => !pos m φ || has φ w
def godProp (m : M) : Nat := (worlds m).foldl (fun a w => if godlike m w then a + 2 ^ w else a) 0
def ess (m : M) (had : Bool) (φ w : Nat) : Bool :=
  (!had || has φ w) && (props m).all fun ψ => !has ψ w || entails m φ ψ
def ne (m : M) (had : Bool) (w : Nat) : Bool :=
  (props m).all fun φ => !ess m had φ w || (worlds m).all fun v => has φ v
def neProp (m : M) (had : Bool) : Nat :=
  (worlds m).foldl (fun a w => if ne m had w then a + 2 ^ w else a) 0
def premises : Nat := 6
def premise (i : Nat) (m : M) : Bool :=
  match i with
  | 0 => (props m).all fun φ => pos m (all_ m - φ) == !pos m φ
  | 1 => (props m).all fun φ => (props m).all fun ψ => !pos m φ || !entails m φ ψ || pos m ψ
  | 2 => pos m (godProp m)
  | 3 => pos m (neProp m true)
  | 4 => pos m (neProp m false)
  | _ => m.n == 2
def conclusions : Nat := 1
def conclusion (_ : Nat) (m : M) : Bool := (worlds m).all (godlike m)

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
