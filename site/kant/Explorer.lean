import Kant

/-! The explorer's verdicts, computed from the definitions in `Kant/` for three
agents. `site/kant/test_lab.mjs` compares the table with
`docs/kant/explorer/lab.js`. -/

open Kant

abbrev A := Fin 3

/-- Each maxim's two verdicts, read off its definition. The `Iff.rfl`s tie the
computed propositions to `Inconceivable` and `SelfDefeating`. -/
def promise (law : A → Prop) [DecidablePred law] : Bool × Bool :=
  have _ : Inconceivable (falsePromise A) law ↔ ¬ ∃ a, ¬ law a := Iff.rfl
  have _ : SelfDefeating (falsePromise A) law 0 ↔ ¬ ∃ a, ¬ law a := Iff.rfl
  (decide (¬ ∃ a, ¬ law a), decide (¬ ∃ a, ¬ law a))

def death (law : A → Prop) : Bool × Bool :=
  have _ : Inconceivable (suicide A) law ↔ ¬ True := Iff.rfl
  have _ : SelfDefeating (suicide A) law 0 ↔ ¬ True := Iff.rfl
  (decide (¬ True), decide (¬ True))

def alone (law : A → Prop) [DecidablePred law] : Bool × Bool :=
  have _ : Inconceivable (onlyIfAlone A) law ↔ ¬ True := Iff.rfl
  have _ : SelfDefeating (onlyIfAlone A) law 0 ↔ ¬ ∀ a, law a → a = 0 := Iff.rfl
  (decide (¬ True), decide (¬ ∀ a, law a → a = 0))

/-- The law the maxim is tried as: for everyone, or for the agent alone. -/
instance : DecidablePred (everyone : A → Prop) := fun _ => inferInstanceAs (Decidable True)
instance : DecidablePred (lone (0 : A)) := fun a => inferInstanceAs (Decidable (a = 0))

def show_ (name width : String) (v : Bool × Bool) : String :=
  s!"{name} {width} {if v.1 then 1 else 0} {if v.2 then 1 else 0}"

def main : IO Unit := do
  IO.println (show_ "promise" "all" (promise everyone))
  IO.println (show_ "promise" "me" (promise (lone 0)))
  IO.println (show_ "death" "all" (death everyone))
  IO.println (show_ "death" "me" (death (lone 0)))
  IO.println (show_ "alone" "all" (alone everyone))
  IO.println (show_ "alone" "me" (alone (lone 0)))

#eval main
