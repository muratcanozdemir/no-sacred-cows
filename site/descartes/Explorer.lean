import Descartes

/-! The explorer's table: for each choice of what is certain without argument,
what can then be got. `site/descartes/test_lab.mjs` compares it with
`docs/descartes/explorer/lab.js`. -/

open Descartes Descartes.Circle

def choices : List Item := [.premises, .god, .rule, .memory]

def shown : List Item := [.premises, .god, .rule, .remembered]

def subsets : List Item → List (List Item)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

/-- No rule leads out of the computed list, so `got_iff` applies. -/
def closed (base : List Item) : Bool :=
  rules.all fun r => !(r.1.all (closure base).contains) || (closure base).contains r.2

#guard (subsets choices).all closed

def bits (held all : List Item) : String :=
  String.join (all.map fun i => if held.contains i then "1" else "0")

def main : IO Unit :=
  for base in subsets choices do
    IO.println s!"{bits base choices} {bits (closure base) shown}"

#eval main
