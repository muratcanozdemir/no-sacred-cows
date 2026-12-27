import Spinoza
import Hume
import Kant
import Descartes
import Leibniz
import Berkeley
import Locke
import Anselm
import Avicenna
import Aquinas
import Clarke
import Paley
import Godel
import Justification
import Trinity
import Eucharist
import Baptism
import Predestination
import Fragmentation
import Consciousness
import Responsibility
import Lean
open Lean Meta

/-- assumed: the conclusion is literally a hypothesis.
    oneStep: the proof is one hypothesis applied to other hypotheses only. -/
def classify (_n : Name) (info : ConstantInfo) : MetaM (Option String) := do
  let some val := info.value? (allowOpaque := true) | return none
  -- also catches a hypothesis `∀ x, P x → Q x` restated as the conclusion
  let direct ← forallTelescope info.type fun xs concl => do
    for j in [0:xs.size + 1] do
      let rest ← mkForallFVars (xs.extract j xs.size) concl
      for x in xs.extract 0 j do
        if (← inferType x) == rest then return true
    return false
  if direct then return some "assumed"
  lambdaTelescope val fun xs body => do
    let f := body.getAppFn
    if f.isFVar && xs.contains f && body.getAppArgs.all (·.isFVar) then
      return some "oneStep"
    return none

def intro (total : Nat) : String :=
  s!"# Theorems that assume their point

Written by `lake env lean Audit.lean`: a mechanical check over the {total} theorems
in this project. It does not judge whether a premise is reasonable. It only finds
conclusions assumed literally, so both lists are a floor: a conclusion can be
assumed in two or three hypotheses that merely chain into it, and many here are.
"

def audit (root : Name) : MetaM Unit := do
  let env ← getEnv
  let mut total := 0
  let mut unsound : Array Name := #[]
  let mut assumed : Array String := #[]
  let mut oneStep : Array String := #[]
  -- a premise must be a named `Prop`, not a declaration that merely exists:
  -- no axiom, opaque constant, or unsafe/partial definition of our own
  let mut smuggled : Array Name := #[]
  for (n, info) in env.constants.toList do
    let some m := env.getModuleIdxFor? n | continue
    if (env.header.moduleNames[m.toNat]!).getRoot != root || n.isInternalDetail then continue
    match info with
    | .axiomInfo _ | .opaqueInfo _ => smuggled := smuggled.push n
    | .defnInfo d => if d.safety != .safe then smuggled := smuggled.push n
    | _ => pure ()
  for (n, info) in env.constants.toList do
    if let .thmInfo _ := info then
      let some m := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[m.toNat]!
      if mod.getRoot != root || n.isInternalDetail then continue
      total := total + 1
      -- no `sorry`, no axiom of our own
      if (← collectAxioms n).any (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a) then
        unsound := unsound.push n
      let short := s!"`{n.toString.replace s!"{root}." ""}`"
      match ← classify n info with
      | some "assumed" => assumed := assumed.push short
      | some _ => oneStep := oneStep.push short
      | none => pure ()
  let list (xs : Array String) :=
    if xs.isEmpty then "None." else ", ".intercalate (xs.qsort (· < ·)).toList
  IO.FS.writeFile s!"{root}/assumed.md" <|
    intro total ++
    s!"\n## The conclusion is literally a hypothesis ({assumed.size})\n\n" ++
    s!"These check nothing.\n\n{list assumed}\n\n" ++
    s!"## The proof applies one hypothesis, once ({oneStep.size})\n\n" ++
    s!"The hypothesis does all the work. Some are fair: the demonstration is itself a\nsingle citation.\n\n" ++
    s!"{list oneStep}\n"
  IO.println s!"{root}: total {total}, assumed {assumed.size}, oneStep {oneStep.size}"
  unless smuggled.isEmpty do
    throwError "audit failed: axiom, opaque, unsafe or partial declaration in {root}: {smuggled}"
  unless unsound.isEmpty && assumed.isEmpty do
    throwError "audit failed: sorry or custom axiom in {unsound}; assumed {assumed}"

#eval audit `Spinoza
#eval audit `Hume

#eval audit `Kant
#eval audit `Descartes
#eval audit `Leibniz
#eval audit `Berkeley
#eval audit `Locke
#eval audit `Anselm
#eval audit `Avicenna
#eval audit `Aquinas
#eval audit `Clarke
#eval audit `Paley
#eval audit `Godel
#eval audit `Justification
#eval audit `Trinity
#eval audit `Eucharist
#eval audit `Baptism
#eval audit `Predestination
#eval audit `Fragmentation
#eval audit `Consciousness
#eval audit `Responsibility
