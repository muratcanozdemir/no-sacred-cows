import Spinoza
import Lean
open Lean Meta

/-- assumed: the conclusion is literally a hypothesis.
    oneStep: the proof is one hypothesis applied to other hypotheses only. -/
def classify (n : Name) (info : ConstantInfo) : MetaM (Option String) := do
  let some val := info.value? (allowOpaque := true) | return none
  let direct ← forallTelescope info.type fun xs concl => do
    for x in xs do
      if (← inferType x) == concl then return true
    return false
  if direct then return some "assumed"
  lambdaTelescope val fun xs body => do
    let f := body.getAppFn
    if f.isFVar && xs.contains f && body.getAppArgs.all (·.isFVar) then
      return some "oneStep"
    return none

#eval show MetaM Unit from do
  let env ← getEnv
  let mut total := 0
  for (n, info) in env.constants.toList do
    if let .thmInfo _ := info then
      let some m := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[m.toNat]!
      if mod.getRoot != `Spinoza || n.isInternalDetail then continue
      total := total + 1
      if let some k ← classify n info then
        IO.println s!"{k} {mod.components.getLast!} {n}"
  IO.println s!"total {total}"
