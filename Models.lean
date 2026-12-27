import Witnesses

/-! The hypotheses of every theorem the site shows can be true together.

A theorem with contradictory hypotheses proves anything. For each theorem cited by a verdict, a
premise, a repair or a finding, this file asks for values of all its variables that satisfy all its
hypotheses, with every domain inhabited, and has the kernel check them. It first searches small
models itself; where that fails, a model written by hand is required (see `Witnesses.lean`). A
theorem concluding `False` is left out: its point is that there is no model.

`MODELS_SHARD=i/n` checks the `i`th of `n` shares, so that one run of Lean holds less in memory.

It shows consistency only. A model may be degenerate (a predicate true of nothing), and it says
nothing about whether the hypotheses are true. -/

open Lean Meta Elab Term

namespace Models

/-- The strings under `thm` or `thms`, whether one or a list. -/
def thmsOf (v : Json) : List String :=
  ["thm", "thms"].flatMap fun k =>
    match v.getObjVal? k with
    | .ok (.str s) => if s.isEmpty then [] else [s]
    | .ok (.arr a) => a.toList.filterMap fun x => x.getStr?.toOption
    | _ => []

/-- The entries of a JSON object or array. -/
def entries (f : String) : IO (List Json) := do
  let .ok j := Json.parse (← IO.FS.readFile f) | throw (IO.userError f)
  match j with
  | .obj m => return m.toList.map (·.2)
  | .arr a => return a.toList
  | _ => throw (IO.userError f)

/-- `site/build.py` also shows under Spinoza's Part `k`, proposition `n` every theorem named
`Ek.pn`, with an optional corollary or suffix. The same rule here. -/
def namedFor (props : List String) (n : Name) : Bool :=
  match n.components.map (·.toString) with
  | ["Spinoza", part, thm] =>
      props.any fun p => match p.splitOn "p" with
        | [k, m] => part == s!"E{k}" &&
            (thm == s!"p{m}" || thm.startsWith s!"p{m}_" ||
              match (thm.dropPrefix? s!"p{m}c").map (·.toString) with
              | some rest =>
                  let tail := rest.toList.dropWhile Char.isDigit
                  tail.isEmpty || tail.head? == some '_'
              | none => false)
        | _ => false
  | _ => false

/-- Every theorem the site shows: under a verdict, a premise, a repair or a finding. -/
def cited : MetaM (List (String × String)) := do
  let mut out := []
  let books := [("Spinoza", "site")] ++
    ["Hume", "Kant", "Descartes", "Leibniz", "Berkeley", "Locke", "Anselm", "Avicenna", "Aquinas",
      "Clarke", "Paley", "Godel"].map (fun (n : String) => (n, s!"site/{n.toLower}"))
  for (root, dir) in books do
    for f in ["verdicts", "premises", "repairs", "findings"] do
      for v in ← entries s!"{dir}/{f}.json" do
        for t in thmsOf v do out := (root, t) :: out
  for d in ["baptism", "eucharist", "fragmentation", "predestination", "trinity"] do
    for r in ← entries s!"site/theology/{d}/results.json" do
      for t in thmsOf r do out := (d.capitalize, t) :: out
  for r in ← entries "site/consciousness/results.json" do
    for t in thmsOf r do out := ("Consciousness", t) :: out
  for r in ← entries "site/responsibility/results.json" do
    for t in thmsOf r do out := ("Responsibility", t) :: out
  for r in ← entries "site/theology/justification/claims.json" do
    for t in thmsOf r do out := ("Justification", t) :: out
  let .ok (.obj m) := Json.parse (← IO.FS.readFile "site/verdicts.json")
    | throwError "site/verdicts.json"
  let props := m.toList.map (·.1)
  let env ← getEnv
  for (n, info) in env.constants.toList do
    if let .thmInfo _ := info then
      if namedFor props n then
        out := ("Spinoza", (n.toString.drop "Spinoza.".length).toString) :: out
  return out.eraseDups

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
      `Predestination, `Fragmentation, `Consciousness, `Responsibility].contains (env.header.moduleNames[m.toNat]!).getRoot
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

/-- The parts of a conjunction. -/
partial def conjuncts (e : Expr) : List Expr :=
  match e.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => [e]

/-- A theorem concluding `False`, or `p` together with `¬p`, says that its premises cannot all
be true. -/
def reductio (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ b => do
    let cs := conjuncts b
    return b.isConstOf ``False || cs.any fun c => cs.any fun d => d.not? == some c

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

/-- The share to check, from `MODELS_SHARD`; all of them when it is unset. -/
def shard : IO (Nat × Nat) := do
  let some s ← IO.getEnv "MODELS_SHARD" | return (0, 1)
  match (s.splitOn "/").map String.toNat? with
  | [some i, some n] =>
    if i < n then return (i, n) else throw <| IO.userError s!"MODELS_SHARD={s}: need i < n"
  | _ => throw <| IO.userError s!"MODELS_SHARD={s}: expected i/n"

def check : TermElabM Unit := do
  let (i, shards) ← shard
  let mut index := 0
  let mut total := 0
  let mut withH := 0
  let mut bySearch := 0
  let mut byHand := 0
  let mut reductios := 0
  let mut missing : Array Name := #[]
  let mut seen : NameSet := {}
  for (root, t) in ← cited do
    let some n ← resolve root t | throwError "no theorem {t} in {root}"
    if seen.contains n then continue
    seen := seen.insert n
    let mine := index % shards == i
    index := index + 1
    unless mine do continue
    total := total + 1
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
