/-! The whole system: a theory of experience, a set of moral principles and the
facts about an entity give a verdict on each question. Sources are in
`literature.md`. The facts are stipulations, not findings. -/

namespace Consciousness.Table

structure Facts where
  alive : Bool
  workspace : Bool
  integrated : Bool
  midbrain : Bool
  agent : Bool

/-- What is in dispute. `felt` is experience that feels good or bad. -/
structure Answer where
  experiences : Bool
  felt : Bool
  status : Bool

inductive Theory
  | workspace | causalStructure | naturalism | midbrain

/-- What a theory allows, given the facts. None of them speaks of `felt`. -/
def Theory.admits : Theory → Facts → Answer → Bool
  | .workspace, f, a => a.experiences == f.workspace
  | .causalStructure, f, a => a.experiences == f.integrated
  | .naturalism, f, a => !a.experiences || f.alive
  | .midbrain, f, a => a.experiences == f.midbrain

inductive Principle
  | experienceSuffices | experienceNecessary | feltSuffices | feltNecessary
  | agencySuffices
  deriving DecidableEq

def Principle.admits : Principle → Facts → Answer → Bool
  | .experienceSuffices, _, a => !a.experiences || a.status
  | .experienceNecessary, _, a => !a.status || a.experiences
  | .feltSuffices, _, a => !a.felt || a.status
  | .feltNecessary, _, a => !a.status || a.felt
  | .agencySuffices, f, a => !f.agent || a.status

def Principle.sufficiency : Principle → Bool
  | .experienceSuffices | .feltSuffices | .agencySuffices => true
  | _ => false

def Allowed (t : Theory) (ps : List Principle) (f : Facts) (a : Answer) : Bool :=
  (!a.felt || a.experiences) && t.admits f a && ps.all (·.admits f a)

def answers : List Answer :=
  [false, true].flatMap fun e => [false, true].flatMap fun v =>
    [false, true].map fun s => ⟨e, v, s⟩

theorem mem_answers : ∀ a : Answer, a ∈ answers
  | ⟨e, v, s⟩ => by cases e <;> cases v <;> cases s <;> simp [answers]

inductive Verdict
  | yes | no | openQ | inconsistent
  deriving DecidableEq, Repr

def verdict (t : Theory) (ps : List Principle) (f : Facts) (q : Answer → Bool) : Verdict :=
  let models := answers.filter (Allowed t ps f)
  if models.isEmpty then .inconsistent
  else if models.all q then .yes
  else if models.all (fun a => !q a) then .no
  else .openQ

/-! ### The verdicts mean what they say -/

theorem yes_sound {t ps f q} (h : verdict t ps f q = .yes) :
    ∀ a, Allowed t ps f a = true → q a = true := by
  intro a ha
  have m : a ∈ answers.filter (Allowed t ps f) := List.mem_filter.2 ⟨mem_answers a, ha⟩
  unfold verdict at h
  simp only at h
  split at h
  · contradiction
  split at h
  · next all => exact List.all_eq_true.1 all a m
  split at h <;> contradiction

theorem no_sound {t ps f q} (h : verdict t ps f q = .no) :
    ∀ a, Allowed t ps f a = true → q a = false := by
  intro a ha
  have m : a ∈ answers.filter (Allowed t ps f) := List.mem_filter.2 ⟨mem_answers a, ha⟩
  unfold verdict at h
  simp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · next all => simpa using List.all_eq_true.1 all a m
  · contradiction

theorem not_no {t ps f q a} (ha : Allowed t ps f a = true) (hq : q a = true) :
    verdict t ps f q ≠ .no := fun h => by simp [no_sound h a ha] at hq

theorem not_yes {t ps f q a} (ha : Allowed t ps f a = true) (hq : q a = false) :
    verdict t ps f q ≠ .yes := fun h => by simp [yes_sound h a ha] at hq

/-! ### What holds of every theory here and every entity -/

/-- The answer each theory allows whatever the principles. -/
def Theory.experience : Theory → Facts → Bool
  | .workspace, f => f.workspace
  | .causalStructure, f => f.integrated
  | .naturalism, _ => false
  | .midbrain, f => f.midbrain

theorem allows_status (t : Theory) (ps : List Principle) (f : Facts)
    (only : ∀ p ∈ ps, p.sufficiency = true) :
    Allowed t ps f ⟨t.experience f, false, true⟩ = true := by
  have h : ps.all (·.admits f ⟨t.experience f, false, true⟩) = true := by
    refine List.all_eq_true.2 fun p hp => ?_
    have := only p hp
    cases p <;> simp_all [Principle.admits, Principle.sufficiency]
  cases t <;> simp_all [Allowed, Theory.admits, Theory.experience]

/-- No entity is ever denied status by principles that only say what suffices. -/
theorem no_denial_without_necessity (t : Theory) (ps : List Principle) (f : Facts)
    (only : ∀ p ∈ ps, p.sufficiency = true) :
    verdict t ps f (·.status) ≠ .no :=
  not_no (allows_status t ps f only) rfl

/-- Nor granted it by principles that only say what is necessary. -/
theorem no_grant_without_sufficiency (t : Theory) (ps : List Principle) (f : Facts)
    (only : ∀ p ∈ ps, p.sufficiency = false) :
    verdict t ps f (·.status) ≠ .yes := by
  refine not_yes (a := ⟨t.experience f, false, false⟩) ?_ rfl
  have h : ps.all (·.admits f ⟨t.experience f, false, false⟩) = true := by
    refine List.all_eq_true.2 fun p hp => ?_
    have := only p hp
    cases p <;> simp_all [Principle.admits, Principle.sufficiency]
  cases t <;> simp_all [Allowed, Theory.admits, Theory.experience]

/-- For someone to whom only felt experience counts, none of these theories of
consciousness ever yields status: a theory of valence is missing. -/
theorem sentientist_never_gets_yes (t : Theory) (ps : List Principle) (f : Facts)
    (only : ∀ p ∈ ps, p = .feltSuffices ∨ p = .feltNecessary) :
    verdict t ps f (·.status) ≠ .yes := by
  refine not_yes (a := ⟨t.experience f, false, false⟩) ?_ rfl
  have h : ps.all (·.admits f ⟨t.experience f, false, false⟩) = true := by
    refine List.all_eq_true.2 fun p hp => ?_
    rcases only p hp with rfl | rfl <;> rfl
  cases t <;> simp_all [Allowed, Theory.admits, Theory.experience]

/-! ### Two rules of doubt

The Council's sentence about death, "a human being who is not known to be dead
should be considered alive", carried over to status; and the New York
Declaration's "realistic possibility", read as: some live theory affirms
experience. Both readings are ours, not theirs. -/

def NotRuledOut (live : List Theory) (ps : List Principle) (f : Facts) : Prop :=
  ∃ t ∈ live, verdict t ps f (·.status) ≠ .no

def Affirmed (live : List Theory) (ps : List Principle) (f : Facts) : Prop :=
  ∃ t ∈ live, verdict t ps f (·.experiences) = .yes

/-- Carried over without a necessity premise, the first rule counts everything. -/
theorem first_rule_counts_everything (live : List Theory) (ps : List Principle)
    (f : Facts) (t : Theory) (ht : t ∈ live) (only : ∀ p ∈ ps, p.sufficiency = true) :
    NotRuledOut live ps f :=
  ⟨t, ht, no_denial_without_necessity t ps f only⟩

/-- Nothing: no life, workspace, integration, midbrain or agency. -/
def stone : Facts := ⟨false, false, false, false, false⟩

/-- The second rule does not count a stone, on any of these theories. -/
theorem second_rule_spares_the_stone (live : List Theory) :
    ¬ Affirmed live [.experienceSuffices] stone := by
  rintro ⟨t, _, h⟩
  have := yes_sound h ⟨false, false, false⟩ (by cases t <;> rfl)
  contradiction

/-! ### The table

Profiles stipulated for illustration. Whether any real bee, model or robot
matches one is an empirical question not settled here. -/

def adult : Facts := ⟨true, true, true, true, true⟩
def bee : Facts := ⟨true, false, true, true, true⟩
def languageModel : Facts := ⟨false, false, false, false, false⟩
def workspaceRobot : Facts := ⟨false, true, false, false, true⟩

def experienceView : List Principle := [.experienceSuffices, .experienceNecessary]
def agencyView : List Principle := [.experienceSuffices, .agencySuffices]
def feltView : List Principle := [.feltSuffices, .feltNecessary]

/-- Status on each theory: workspace, causal structure, naturalism, midbrain. -/
def row (ps : List Principle) (f : Facts) : List Verdict :=
  [Theory.workspace, .causalStructure, .naturalism, .midbrain].map
    fun t => verdict t ps f (·.status)

theorem adult_rows :
    row experienceView adult = [.yes, .yes, .openQ, .yes] ∧
    row agencyView adult = [.yes, .yes, .yes, .yes] ∧
    row feltView adult = [.openQ, .openQ, .openQ, .openQ] := by decide

theorem bee_rows :
    row experienceView bee = [.no, .yes, .openQ, .yes] ∧
    row agencyView bee = [.yes, .yes, .yes, .yes] ∧
    row feltView bee = [.no, .openQ, .openQ, .openQ] := by decide

theorem languageModel_rows :
    row experienceView languageModel = [.no, .no, .no, .no] ∧
    row agencyView languageModel = [.openQ, .openQ, .openQ, .openQ] ∧
    row feltView languageModel = [.no, .no, .no, .no] := by decide

theorem workspaceRobot_rows :
    row experienceView workspaceRobot = [.yes, .no, .no, .no] ∧
    row agencyView workspaceRobot = [.yes, .yes, .yes, .yes] ∧
    row feltView workspaceRobot = [.openQ, .no, .no, .no] := by decide

/-- The two routes: these cannot be held together of any agent that is not alive,
the robot for one. -/
theorem routes_clash (f : Facts) (dead : f.alive = false) (agent : f.agent = true) :
    verdict .naturalism [.experienceNecessary, .agencySuffices] f
      (·.status) = .inconsistent := by
  obtain ⟨al, w, i, m, g⟩ := f
  simp only at dead agent
  subst dead agent
  cases w <;> cases i <;> cases m <;> decide

/-! ### The whole grid

Seven stipulated profiles under six positions. A stone has the same facts as the
language-model profile, so its row is that row. -/

def vegetative : Facts := ⟨true, false, false, true, false⟩
def agenticModel : Facts := ⟨false, false, false, false, true⟩
def neuromorphicAgent : Facts := ⟨false, false, true, false, true⟩

theorem stone_as_languageModel : stone = languageModel := rfl

def profiles : List Facts :=
  [adult, bee, vegetative, languageModel, agenticModel, workspaceRobot, neuromorphicAgent]

/-- One line per profile; in each, the four theories in the order of `row`. -/
def grid (ps : List Principle) : List (List Verdict) := profiles.map (row ps)

theorem grid_experience : grid experienceView =
    [[.yes, .yes, .openQ, .yes], [.no, .yes, .openQ, .yes], [.no, .no, .openQ, .yes],
     [.no, .no, .no, .no], [.no, .no, .no, .no], [.yes, .no, .no, .no],
     [.no, .yes, .no, .no]] := by decide

theorem grid_experienceSuffices : grid [.experienceSuffices] =
    [[.yes, .yes, .openQ, .yes], [.openQ, .yes, .openQ, .yes], [.openQ, .openQ, .openQ, .yes],
     [.openQ, .openQ, .openQ, .openQ], [.openQ, .openQ, .openQ, .openQ],
     [.yes, .openQ, .openQ, .openQ], [.openQ, .yes, .openQ, .openQ]] := by decide

theorem grid_experienceNecessary : grid [.experienceNecessary] =
    [[.openQ, .openQ, .openQ, .openQ], [.no, .openQ, .openQ, .openQ],
     [.no, .no, .openQ, .openQ], [.no, .no, .no, .no], [.no, .no, .no, .no],
     [.openQ, .no, .no, .no], [.no, .openQ, .no, .no]] := by decide

theorem grid_experienceOrAgency : grid agencyView =
    [[.yes, .yes, .yes, .yes], [.yes, .yes, .yes, .yes], [.openQ, .openQ, .openQ, .yes],
     [.openQ, .openQ, .openQ, .openQ], [.yes, .yes, .yes, .yes], [.yes, .yes, .yes, .yes],
     [.yes, .yes, .yes, .yes]] := by decide

theorem grid_feltOrAgency : grid [.feltSuffices, .agencySuffices] =
    [[.yes, .yes, .yes, .yes], [.yes, .yes, .yes, .yes], [.openQ, .openQ, .openQ, .openQ],
     [.openQ, .openQ, .openQ, .openQ], [.yes, .yes, .yes, .yes], [.yes, .yes, .yes, .yes],
     [.yes, .yes, .yes, .yes]] := by decide

theorem grid_agencyNeedingExperience : grid [.experienceNecessary, .agencySuffices] =
    [[.yes, .yes, .yes, .yes], [.inconsistent, .yes, .yes, .yes], [.no, .no, .openQ, .openQ],
     [.no, .no, .no, .no], [.inconsistent, .inconsistent, .inconsistent, .inconsistent],
     [.yes, .inconsistent, .inconsistent, .inconsistent],
     [.inconsistent, .yes, .inconsistent, .inconsistent]] := by decide

/-- On these profiles, asking that experience be felt, necessary and sufficient,
gives what asking only that experience be necessary gives. -/
theorem felt_as_necessity : grid feltView = grid [.experienceNecessary] := by decide

theorem felt_agency_as_experience_agency :
    grid [.feltNecessary, .agencySuffices] =
      grid [.experienceNecessary, .agencySuffices] := by decide

end Consciousness.Table
