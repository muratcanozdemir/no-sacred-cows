import Consciousness.Valence

/-! Views on which feeling comes from a body regulating itself (`literature.md`,
"Feeling and homeostasis"). Two things are taken from them.

The first is a premise, `FeltAtRoot`: whatever has experiences has some that
feel good or bad. Solms and Singer and Damasio hold that consciousness is
affective at its root; reading that as ruling out a conscious being that never
feels is ours.

The second is three demands a being must meet to be conscious. `rankedNeeds` is
Solms's, read as necessary and sufficient. The brainstem demand is the table's
`midbrain` theory, identified by us with Singer and Damasio's brainstem-centred
view, and the demand for life is its `naturalism`, which is as far as Seth goes:
necessary, not sufficient. Which being meets which demand is stipulated. -/

namespace Consciousness.Homeostasis

open Table Valence

/-- What Solms asks about. -/
structure Needs where
  /-- it keeps some variable of its own within bounds -/
  regulates : Bool
  /-- it has several needs, and must rank them where no ready response will do -/
  ranks : Bool

def rankedNeeds (n : Needs) (x : Answer) : Bool :=
  x.experiences == (n.regulates && n.ranks)

/-- Whatever experiences, feels. The converse is part of every answer set here. -/
def FeltAtRoot (x : Answer) : Bool := x.felt == x.experiences

/-! ### What the premise rules out -/

/-- An account of valence whose fact a being lacks, held with the premise, leaves
no room for that being to be conscious. -/
theorem premise_and_missing_fact (t : Theory) (a : Account) (ps : List Principle)
    (f : Facts) (s : Signs) (x : Answer) (missing : a.holds s = false)
    (h : Valence.Allowed t a ps f s x = true) (root : FeltAtRoot x = true) :
    x.experiences = false := by
  simp only [Valence.Allowed, Bool.and_eq_true, beq_iff_eq] at h
  simp only [FeltAtRoot, beq_iff_eq] at root
  have felt := h.2
  rw [root, missing, Bool.and_false] at felt
  exact felt

/-- So where a theory makes such a being conscious, the three cannot be held
together. -/
theorem premise_clashes_with_neutral_experience (a : Account) :
    verdictOf (fun x => Valence.Allowed .workspace a [] adult none' x && FeltAtRoot x)
      (·.status) = .inconsistent := by
  cases a <;> decide

/-- With the premise, counting only felt experience gives, theory by theory and entity
by entity, the verdicts of counting experience. -/
theorem felt_at_root_reads_as_experience (t : Theory) (ps : List Principle) (f : Facts) :
    verdictOf (fun x => Table.Allowed t ps f x && FeltAtRoot x) (·.status) =
      verdict t (ps.map asExperience) f (·.status) := by
  rw [verdict_eq]
  refine verdictOf_congr (fun x hx => ⟨x, ?_, rfl⟩)
    (fun y hy => ⟨{ y with felt := y.experiences }, ?_, rfl⟩)
  · simp only [Table.Allowed, FeltAtRoot, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨⟨v, ht⟩, hp⟩, e⟩ := hx
    simp only [Table.Allowed, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨⟨v, ht⟩, fun p hm => ?_⟩
    rw [admits_asExperience p f x e]
    exact List.all_eq_true.1 hp p hm
  · simp only [Table.Allowed, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy
    obtain ⟨⟨_, ht⟩, hp⟩ := hy
    simp only [Table.Allowed, FeltAtRoot, Bool.and_eq_true, beq_self_eq_true, and_true,
      List.all_eq_true]
    refine ⟨⟨by simp, ?_⟩, fun p hm => ?_⟩
    · rw [(admits_felt_irrelevant t .agencySuffices f y _).1]; exact ht
    · rw [← admits_asExperience p f _ rfl, (admits_felt_irrelevant t p f y _).2]
      exact hp p hm

/-! ### Three demands -/

inductive Demand
  | ranked | brainstem | life

def Demand.admits : Demand → Facts → Needs → Answer → Bool
  | .ranked, _, n, x => rankedNeeds n x
  | .brainstem, f, _, x => Theory.midbrain.admits f x
  | .life, f, _, x => Theory.naturalism.admits f x

/-- The verdict on status under one demand, with felt experience alone counting
and the premise that experience is felt. -/
def status (d : Demand) (f : Facts) (n : Needs) : Verdict :=
  verdictOf
    (fun x => (!x.felt || x.experiences) && d.admits f n x && FeltAtRoot x &&
      feltView.all (·.admits f x))
    (·.status)

def demands : List Demand := [.ranked, .brainstem, .life]

/-- Built, not alive, without a brainstem, with several needs to rank. -/
def builtAgent : Facts × Needs := (⟨false, false, false, false, true⟩, ⟨true, true⟩)
def thermostat : Facts × Needs := (stone, ⟨true, false⟩)
def cell : Facts × Needs := (⟨true, false, false, false, false⟩, ⟨true, false⟩)
def person : Facts × Needs := (adult, ⟨true, true⟩)

def row (b : Facts × Needs) : List Verdict := demands.map (status · b.1 b.2)

theorem builtAgent_row : row builtAgent = [.yes, .no, .no] := by decide
theorem thermostat_row : row thermostat = [.no, .no, .no] := by decide
theorem cell_row : row cell = [.no, .no, .openQ] := by decide
theorem person_row : row person = [.yes, .yes, .openQ] := by decide

/-! ### Ranked needs and life together -/

/-- Held together they say that only the living rank several needs of their
own. -/
theorem only_the_living_rank (f : Facts) (n : Needs) (x : Answer)
    (ranked : rankedNeeds n x = true) (life : Theory.naturalism.admits f x = true)
    (both : (n.regulates && n.ranks) = true) : f.alive = true := by
  simp only [rankedNeeds, beq_iff_eq] at ranked
  simpa [Theory.admits, ranked, both] using life

/-- So anyone holding both must deny that the built agent is as described. -/
theorem builtAgent_splits_them :
    verdictOf
      (fun x => rankedNeeds builtAgent.2 x && Theory.naturalism.admits builtAgent.1 x)
      (·.experiences) = .inconsistent := by decide

end Consciousness.Homeostasis
