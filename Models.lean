import Witnesses

/-! Every set of premises behind a "needs a premise" verdict can be true together.

A theorem with contradictory hypotheses proves anything. For each theorem cited by such a verdict,
this file asks for values of all its variables that satisfy all its hypotheses, with every domain
inhabited, and has the kernel check them. It first searches small models itself; where that fails,
a model written by hand is required (see `Witnesses.lean`). A theorem concluding `False` is left
out: its point is that there is no model.

It shows consistency only. A model may be degenerate (a predicate true of nothing), and it says
nothing about whether the premises are true. -/

open Lean Meta Elab Term

namespace Models

/-- The theorems cited by a verdict that says a premise is needed. -/
def cited : IO (List (String × String)) := do
  let mut out := []
  let books := [("Spinoza", "site/verdicts.json")] ++
    ["Hume", "Kant", "Descartes", "Leibniz", "Berkeley", "Locke", "Anselm", "Avicenna", "Aquinas",
      "Clarke", "Paley", "Godel"].map (fun (n : String) => (n, s!"site/{n.toLower}/verdicts.json"))
  for (root, f) in books do
    let .ok j := Json.parse (← IO.FS.readFile f) | throw (IO.userError f)
    let .obj m := j | throw (IO.userError f)
    for (_, v) in m.toList do
      if (v.getObjValAs? String "v").toOption == some "premise" then
        for t in (v.getObjValAs? (List String) "thm").toOption.getD [] do out := (root, t) :: out
  for d in ["baptism", "eucharist", "fragmentation", "predestination", "trinity"] do
    let .ok j := Json.parse (← IO.FS.readFile s!"site/theology/{d}/results.json")
      | throw (IO.userError d)
    let .ok a := j.getArr? | throw (IO.userError d)
    for r in a do
      if (r.getObjValAs? String "verdict").toOption == some "Needs a premise" then
        for t in (r.getObjValAs? (List String) "thms").toOption.getD [] do
          out := (d.capitalize, t) :: out
  return out.eraseDups.reverse

def resolve (root t : String) : MetaM (Option Name) := do
  let env ← getEnv
  for c in [s!"{root}.{t}", t] do
    let n := c.toName
    if env.contains n then
      if let some m := env.getModuleIdxFor? n then
        if (env.header.moduleNames[m.toNat]!).getRoot.toString == root then return some n
  return none

def hasHypotheses (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => do isProp (← inferType x)

/-! ### The search -/

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some m => [`Spinoza, `Hume, `Kant, `Descartes, `Leibniz, `Berkeley, `Locke, `Anselm, `Avicenna,
      `Aquinas, `Clarke, `Paley, `Godel, `Justification, `Trinity, `Eucharist, `Baptism,
      `Predestination, `Fragmentation].contains (env.header.moduleNames[m.toNat]!).getRoot
  | none => false

/-- Unfold this project's own definitions, so that the tactics can see through them. -/
def unfoldOurs (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut e := e
  for _ in [0:4] do
    e ← deltaExpand e (fun n => ours env n && !isStructure env n)
    e ← Core.betaReduce e
  return e

def proveWith (type : Expr) (tac : Syntax) : TermElabM (Option Expr) := do
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) do
      let m ← mkFreshExprSyntheticOpaqueMVar type
      let left ← Tactic.run m.mvarId! (Tactic.evalTactic tac)
      unless left.isEmpty do throwError "goals left"
      let p ← instantiateMVars m
      if p.hasExprMVar || p.hasSorry then throwError "incomplete"
      return some p)
    (fun _ => do s.restore; return none)

def prove (type : Expr) : TermElabM (Option Expr) := do
  let tac ← `(tactic|
    ((iterate 12 (try any_goals (first | intro _ | constructor))) <;>
      (first
        | trivial | rfl | assumption | decide | omega
        | (simp_all (config := { decide := true }) <;> first | done | omega | decide))))
  let type ← instantiateMVars type
  if let some p ← proveWith (← unfoldOurs type) tac then return some p
  proveWith type tac

/-- Values to try for a variable of this type. -/
partial def candidates (type : Expr) (depth : Nat) : TermElabM (List Expr) := do
  if depth > 3 then return []
  if let some _ ← isClass? type then
    return (← synthInstance? type).toList
  let type ← whnf type
  match type with
  | .sort .zero => return [Lean.mkConst ``True, Lean.mkConst ``False]
  | .sort _ =>
      return [Lean.mkConst ``Unit, Lean.mkConst ``Bool, Lean.mkConst ``Nat]
  | .forallE .. =>
      forallTelescopeReducing type fun xs cod => do
        let cod ← whnf cod
        let mut out : List Expr := []
        if cod.isProp then
          out := [Lean.mkConst ``True, Lean.mkConst ``False]
          for i in [0:xs.size] do
            for j in [i+1:xs.size] do
              if ← isDefEq (← inferType xs[i]!) (← inferType xs[j]!) then
                out := out ++ [← mkEq xs[i]! xs[j]!, mkNot (← mkEq xs[i]! xs[j]!)]
                if (← whnf (← inferType xs[i]!)).isConstOf ``Nat then
                  let next := mkApp (Lean.mkConst ``Nat.succ) xs[i]!
                  out := out ++ [← mkEq xs[j]! next, ← mkAppM ``LT.lt #[xs[i]!, xs[j]!],
                    ← mkAppM ``LT.lt #[xs[j]!, xs[i]!]]
          for x in xs do
            let t ← whnf (← inferType x)
            if t.isConstOf ``Bool then out := out ++ [← mkEq x (Lean.mkConst ``true)]
            if t.isConstOf ``Nat then out := out ++ [← mkEq x (mkNatLit 0)]
        else
          for x in xs do
            if ← isDefEq (← inferType x) cod then
              out := out ++ [x]
              if cod.isConstOf ``Nat then out := out ++ [mkApp (Lean.mkConst ``Nat.succ) x]
              if cod.isConstOf ``Bool then out := out ++ [mkApp (Lean.mkConst ``not) x]
          out := out ++ (← candidates cod (depth + 1))
        out.mapM fun b => mkLambdaFVars xs b
  | _ =>
      if type.isConstOf ``Nat then return [mkNatLit 0, mkNatLit 1, mkNatLit 2]
      if type.isConstOf ``Int then return [mkIntLit 0, mkIntLit 1]
      let .const n us := type.getAppFn | return []
      let some (.inductInfo info) := (← getEnv).find? n | return []
      let mut out : List Expr := []
      for c in info.ctors do
        let head := mkAppN (Lean.mkConst c us) (type.getAppArgs.extract 0 info.numParams)
        out := out ++ (← build head (← inferType head) (depth + 1))
        if out.length ≥ 12 then break
      return out.take 12
where
  /-- Apply a constructor to candidates for each of its fields. -/
  build (head type : Expr) (depth : Nat) : TermElabM (List Expr) := do
    match ← whnf type with
    | .forallE _ d b _ =>
        let choices ← if ← isProp d then pure (← prove d).toList else candidates d depth
        let mut out : List Expr := []
        for v in choices do
          out := out ++ (← build (mkApp head v) (b.instantiate1 v) depth)
          if out.length ≥ 12 then break
        return out
    | _ => return [head]

/-- Depth first: a value for each variable and a proof of each hypothesis, in order. -/
partial def search (goal : Expr) (budget : IO.Ref Nat) : TermElabM (Option Expr) := do
  let goal ← instantiateMVars goal
  match goal.app2? ``Exists with
  | some (dom, body) =>
      let choices ← if ← isProp dom then pure (← prove dom).toList else candidates dom 0
      for v in choices do
        if (← budget.get) == 0 then return none
        budget.modify (· - 1)
        let next := (mkApp body v).headBeta
        if let some rest ← search next budget then
          return some (mkApp4 (Lean.mkConst ``Exists.intro goal.getAppFn.constLevels!) dom body v rest)
      return none
  | none => return some (Lean.mkConst ``True.intro)

/-- A theorem concluding `False` says that its premises cannot all be true. -/
def reductio (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ b => return b.isConstOf ``False

/-- A witness found by search and accepted by the kernel. -/
def found (name : Name) (goal : Expr) : TermElabM Bool := do
  let budget ← IO.mkRef 600
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats do
      let some p ← search goal budget | return false
      let p ← instantiateMVars p
      let goal ← instantiateMVars goal
      addDecl <| .thmDecl
        { name := `Models ++ name, levelParams := (collectLevelParams {} goal).params.toList,
          type := goal, value := p }
      return true)
    (fun _ => do s.restore; return false)

def check : TermElabM Unit := do
  let mut total := 0
  let mut withH := 0
  let mut bySearch := 0
  let mut byHand := 0
  let mut reductios := 0
  let mut missing : Array Name := #[]
  for (root, t) in ← cited do
    total := total + 1
    let some n ← resolve root t | throwError "no theorem {t} in {root}"
    let info ← getConstInfo n
    unless ← hasHypotheses info.type do continue
    withH := withH + 1
    if ← reductio info.type then
      reductios := reductios + 1
      continue
    let goal ← premisesOf n
    if let some w := (← getEnv).find? (`Witnesses ++ n) then
      unless ← isDefEq w.type goal do
        throwError "Witnesses.{n} does not state the premises of {n}:\n{goal}"
      let axioms ← collectAxioms w.name
      if axioms.any (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a) then
        throwError "Witnesses.{n} uses {axioms}"
      byHand := byHand + 1
    else if ← found n goal then bySearch := bySearch + 1
    else missing := missing.push n
  -- the search's tactic warnings say nothing about the premises
  Core.resetMessageLog
  IO.println s!"cited {total}, with hypotheses {withH}: {bySearch} by search, {byHand} by hand, {reductios} reductios"
  unless missing.isEmpty do
    for n in missing do
      logInfo m!"no model: theorem {n} :\n  {← premisesOf n}"
    throwError "{missing.size} sets of premises have no model: {missing}"

set_option maxHeartbeats 0 in
#eval check

end Models
