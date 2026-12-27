import Consciousness.Death
import Consciousness.Homeostasis

/-! Death and moral status in one system: a standard of death, a moral position,
a theory of experience and a patient. Sources are in `literature.md`. The
patients' facts are stipulations.

The *moral view* (Nowak; the *Stanford Encyclopedia* traces the appeal to
morality to Veatch): to die is to lose moral status. It is read here at one
time, without irreversibility. McMahan and Lizza reach the higher-brain standard
from what we are, not from status. Nair-Collins and Nowak's report of the
argument supply surviving investment interests; that these are enough for status
is our reading of the premise. Nowak's own ground, affective attitudes necessary
and sufficient, is read as `feltView`. -/

namespace Consciousness.Joined
open Consciousness.Table

structure Case where
  facts : Facts
  circulates : Bool
  breathes : Bool
  open_ : Bool
  /-- Had preferences about how they would be treated. -/
  invested : Bool

def adult : Case := ⟨Table.adult, true, true, true, true⟩
/-- End-stage dementia, still in pain or at ease. -/
def dementia : Case := ⟨⟨true, true, true, true, false⟩, true, true, true, true⟩
def vegetative : Case := ⟨Table.vegetative, true, true, true, true⟩
/-- Total brain failure on a ventilator. -/
def brainFailure : Case := ⟨⟨true, false, false, false, false⟩, true, false, false, true⟩
def corpse : Case := ⟨stone, false, false, false, true⟩

def cases : List Case := [adult, dementia, vegetative, brainFailure, corpse]

structure Position where
  ps : List Principle
  /-- Past investment interests are enough for status now. -/
  past : Bool

def experienceOnly : Position := ⟨experienceView, false⟩
def feltOnly : Position := ⟨feltView, false⟩
def experiencePast : Position := ⟨[.experienceSuffices], true⟩
def feltPast : Position := ⟨feltView, true⟩

def Allowed (p : Position) (t : Theory) (c : Case) (a : Answer) : Bool :=
  Table.Allowed t p.ps c.facts a && (!p.past || !c.invested || a.status)

inductive Standard
  | circulatory | vitalWork | higherBrain | moral

def dead : Standard → Case → Answer → Bool
  | .circulatory, c, _ => !c.circulates
  | .vitalWork, c, _ => !c.open_ && !c.breathes
  | .higherBrain, _, a => !a.experiences
  | .moral, _, a => !a.status

/-- The first three are the standards of `Death.lean`. -/
def Case.patient (c : Case) (a : Answer) : Death.Patient :=
  ⟨c.circulates = true, c.breathes = true, c.open_ = true, a.experiences = true⟩

theorem standards_match (c : Case) (a : Answer) :
    (dead .circulatory c a = true ↔ Death.Circulatory (c.patient a)) ∧
    (dead .vitalWork c a = true ↔ Death.VitalWork (c.patient a)) ∧
    (dead .higherBrain c a = true ↔ Death.HigherBrain (c.patient a)) := by
  cases c; cases a
  simp [dead, Case.patient, Death.Circulatory, Death.VitalWork, Death.HigherBrain]

def judge (models : List Answer) (q : Answer → Bool) : Verdict :=
  if models.isEmpty then .inconsistent
  else if models.all q then .yes
  else if models.all (fun a => !q a) then .no
  else .openQ

def verdictOn (p : Position) (t : Theory) (c : Case) (q : Answer → Bool) : Verdict :=
  judge (answers.filter (Allowed p t c)) q

def theories : List Theory := [.workspace, .causalStructure, .naturalism, .midbrain]
def standards : List Standard := [.circulatory, .vitalWork, .higherBrain, .moral]

/-! ### A moral definition of death needs a necessary condition -/

/-- With principles that only say what suffices, nobody is ever known to be dead
in the moral sense: not a corpse, whatever the theory of experience. -/
theorem never_known_dead (p : Position) (t : Theory) (c : Case)
    (only : ∀ q ∈ p.ps, q.sufficiency = true) :
    verdictOn p t c (dead .moral c) ≠ .yes := by
  intro h
  have ha : Allowed p t c ⟨t.experience c.facts, false, true⟩ = true := by
    simp [Allowed, allows_status t p.ps c.facts only]
  have m : (⟨t.experience c.facts, false, true⟩ : Answer) ∈ answers.filter (Allowed p t c) :=
    List.mem_filter.2 ⟨mem_answers _, ha⟩
  unfold verdictOn judge at h
  split at h
  · contradiction
  split at h
  · next all => have := List.all_eq_true.1 all _ m; simp [dead] at this
  split at h <;> contradiction

/-! ### Past interests -/

/-- If past investments ground status, the invested corpse is not dead, on every
theory. So is the patient with total brain failure. -/
theorem past_interests_outlive_the_body :
    ∀ t ∈ theories,
      verdictOn experiencePast t corpse (dead .moral corpse) = .no ∧
      verdictOn experiencePast t brainFailure (dead .moral brainFailure) = .no := by
  intro t h
  simp [theories] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Add Nowak's necessary condition and the premises clash, except where the
theory leaves open that a corpse or the patient experiences. -/
theorem past_interests_against_affect :
    theories.map (fun t => verdictOn feltPast t corpse (·.felt)) =
      [.inconsistent, .inconsistent, .inconsistent, .inconsistent] ∧
    theories.map (fun t => verdictOn feltPast t brainFailure (·.felt)) =
      [.inconsistent, .inconsistent, .yes, .inconsistent] := by decide

/-! ### What may be done is not yet status

McMahan: a corpse has no rights and cannot be harmed, but respect for the one
who once animated it rules some treatment out. -/

/-- Something is owed concerning a being if it has status, or was someone who
had wishes about its treatment. -/
def restricted (c : Case) (a : Answer) : Bool := a.status || c.invested

/-- Keeping the two apart, the invested corpse is dead and there are still things
not to be done to it, on every theory. -/
theorem corpse_dead_yet_restricted :
    ∀ t ∈ theories,
      verdictOn experienceOnly t corpse (dead .moral corpse) = .yes ∧
      verdictOn experienceOnly t corpse (restricted corpse) = .yes := by
  intro t h
  simp [theories] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- With total brain failure the same holds, except that naturalism, which makes
life only necessary for experience, leaves death open. -/
theorem brain_failure_restricted :
    theories.map (fun t => verdictOn experienceOnly t brainFailure (dead .moral brainFailure)) =
      [.yes, .yes, .openQ, .yes] ∧
    theories.map (fun t => verdictOn experienceOnly t brainFailure (restricted brainFailure)) =
      [.yes, .yes, .yes, .yes] := by decide

/-! ### The higher-brain standard -/

/-- Where status goes with experience, to be dead in the higher-brain sense is
to be dead in the moral sense. -/
theorem higher_brain_is_moral (t : Theory) (c : Case) (a : Answer)
    (h : Allowed experienceOnly t c a = true) :
    dead .higherBrain c a = dead .moral c a := by
  rcases a with ⟨e, v, s⟩
  simp [Allowed, experienceOnly, experienceView, Table.Allowed, Principle.admits] at h
  cases e <;> cases s <;> simp_all [dead]

/-- Where status goes with feeling, they part: a conscious being that feels
nothing good or bad is alive by the one and dead by the other. -/
theorem higher_brain_is_not_affect :
    Allowed feltOnly .workspace adult ⟨true, false, false⟩ = true ∧
    dead .higherBrain adult ⟨true, false, false⟩ = false ∧
    dead .moral adult ⟨true, false, false⟩ = true := by decide

/-! ### A healthy adult -/

/-- On the moral view with only felt experience counting, none of these theories
says that a healthy adult is alive. That experience is felt at root does, on every
theory but naturalism. -/
theorem healthy_adult :
    theories.map (fun t => verdictOn feltOnly t adult (dead .moral adult)) =
      [.openQ, .openQ, .openQ, .openQ] ∧
    theories.map (fun t => judge
      ((answers.filter (Allowed feltOnly t adult)).filter Homeostasis.FeltAtRoot)
      (dead .moral adult)) = [.no, .no, .openQ, .no] := by decide

/-! ### Which standards fit

A standard fits when, on every patient, it says dead exactly of those without
status. -/

def combine (vs : List Verdict) : Verdict :=
  if vs.contains .inconsistent then .inconsistent
  else if vs.contains .no then .no
  else if vs.all (· == .yes) then .yes
  else .openQ

def fit (p : Position) (s : Standard) (t : Theory) : Verdict :=
  combine (cases.map fun c => verdictOn p t c fun a => dead s c a == !a.status)

/-- One line per standard; in each, the four theories. -/
def fits (p : Position) : List (List Verdict) :=
  standards.map fun s => theories.map (fit p s)

theorem fits_experience : fits experienceOnly =
    [[.no, .no, .openQ, .no],
     [.no, .no, .openQ, .yes],
     [.yes, .yes, .yes, .yes],
     [.yes, .yes, .yes, .yes]] := by decide

theorem fits_felt : fits feltOnly =
    [[.no, .no, .openQ, .no],
     [.no, .no, .openQ, .openQ],
     [.openQ, .openQ, .openQ, .openQ],
     [.yes, .yes, .yes, .yes]] := by decide

theorem fits_experiencePast : fits experiencePast =
    [[.no, .no, .no, .no],
     [.no, .no, .no, .no],
     [.no, .no, .no, .no],
     [.yes, .yes, .yes, .yes]] := by decide

theorem fits_feltPast : fits feltPast =
    [[.inconsistent, .inconsistent, .inconsistent, .inconsistent],
     [.inconsistent, .inconsistent, .inconsistent, .inconsistent],
     [.inconsistent, .inconsistent, .inconsistent, .inconsistent],
     [.inconsistent, .inconsistent, .inconsistent, .inconsistent]] := by decide

end Consciousness.Joined
