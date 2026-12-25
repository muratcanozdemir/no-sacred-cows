import Consciousness.Table

/-! What makes an experience feel good or bad. Five accounts from the literature
(`literature.md`), each read as: an experience is felt that way exactly when the
being has the fact the account asks for. Which being has which fact is
stipulated, not found. Each fact is one about the being's experiences: a state
that does the same work outside experience is not counted, and Carruthers, for
one, holds that valence can be unconscious. Only whether an experience feels
good or bad is modelled, not which of the two, since no principle here depends
on it. -/

namespace Consciousness.Valence

open Table

/-- One fact for each account. All but `tone` are functional facts. -/
structure Signs where
  /-- a felt character that nothing further explains -/
  tone : Bool
  /-- the subject wants the experience, or wants it not, for its own sake -/
  wanted : Bool
  /-- it represents something as good or bad for the subject -/
  evaluates : Bool
  /-- it commands more or less of itself -/
  commandsSelf : Bool
  /-- it commands something about the body or the world -/
  commandsWorld : Bool

inductive Account
  | feltQuality | desire | evaluativism | reflexive | worldDirected

def Account.holds : Account → Signs → Bool
  | .feltQuality, s => s.tone
  | .desire, s => s.wanted
  | .evaluativism, s => s.evaluates
  | .reflexive, s => s.commandsSelf
  | .worldDirected, s => s.commandsWorld

/-- The answers a theory of consciousness, the principles and an account of
valence allow together. -/
def Allowed (t : Theory) (a : Account) (ps : List Principle) (f : Facts) (s : Signs)
    (x : Answer) : Bool :=
  Table.Allowed t ps f x && (x.felt == (x.experiences && a.holds s))

def verdictOf (A : Answer → Bool) (q : Answer → Bool) : Verdict :=
  let models := answers.filter A
  if models.isEmpty then .inconsistent
  else if models.all q then .yes
  else if models.all (fun x => !q x) then .no
  else .openQ

theorem verdict_eq (t ps f q) : verdict t ps f q = verdictOf (Table.Allowed t ps f) q := rfl

def verdict' (t : Theory) (a : Account) (ps : List Principle) (f : Facts) (s : Signs)
    (q : Answer → Bool) : Verdict :=
  verdictOf (Allowed t a ps f s) q

/-- Two sets of answers that give the question the same values give the same
verdict. -/
theorem verdictOf_congr {A B q}
    (ab : ∀ x, A x = true → ∃ y, B y = true ∧ q y = q x)
    (ba : ∀ y, B y = true → ∃ x, A x = true ∧ q x = q y) :
    verdictOf A q = verdictOf B q := by
  have mem : ∀ (C : Answer → Bool) x, x ∈ answers.filter C ↔ C x = true := fun C x => by
    simp [List.mem_filter, mem_answers]
  have empty : (answers.filter A).isEmpty = (answers.filter B).isEmpty := by
    rw [Bool.eq_iff_iff]
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem]
    constructor
    · intro h y hy
      obtain ⟨x, hx, _⟩ := ba y hy
      exact h x hx
    · intro h x hx
      obtain ⟨y, hy, _⟩ := ab x hx
      exact h y hy
  have all : ∀ r : Bool → Bool,
      (answers.filter A).all (fun x => r (q x)) =
        (answers.filter B).all (fun x => r (q x)) := fun r => by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, mem]
    constructor
    · intro h y hy
      obtain ⟨x, hx, e⟩ := ba y hy
      exact e ▸ h x hx
    · intro h x hx
      obtain ⟨y, hy, e⟩ := ab x hx
      exact e ▸ h y hy
  have yes := all id
  have no := all (!·)
  simp only [id_eq] at yes
  unfold verdictOf
  simp only [empty, yes, no]

/-! ### With the fact, "felt" reads as "experienced" -/

/-- The principle about experience that stands where one about felt experience
stood. -/
def asExperience : Principle → Principle
  | .feltSuffices => .experienceSuffices
  | .feltNecessary => .experienceNecessary
  | p => p

theorem admits_asExperience (p : Principle) (f : Facts) (x : Answer)
    (h : x.felt = x.experiences) : (asExperience p).admits f x = p.admits f x := by
  cases p <;> simp [asExperience, Principle.admits, h]

/-- A theory does not look at `felt` or `status`, and no principle that
`asExperience` returns looks at `felt`. -/
theorem admits_felt_irrelevant (t : Theory) (p : Principle) (f : Facts) (x : Answer)
    (v : Bool) :
    t.admits f { x with felt := v } = t.admits f x ∧
    (asExperience p).admits f { x with felt := v } = (asExperience p).admits f x := by
  constructor
  · cases t <;> rfl
  · cases p <;> rfl

/-- Where the account's fact is present, every verdict on status is the one got
by writing "experience" for "felt experience" in the principles. -/
theorem felt_reads_as_experience (t : Theory) (a : Account) (ps : List Principle)
    (f : Facts) (s : Signs) (h : a.holds s = true) :
    verdict' t a ps f s (·.status) =
      verdict t (ps.map asExperience) f (·.status) := by
  rw [verdict_eq]
  refine verdictOf_congr (fun x hx => ⟨x, ?_, rfl⟩)
    (fun y hy => ⟨{ y with felt := y.experiences }, ?_, rfl⟩)
  · simp only [Allowed, Table.Allowed, Bool.and_eq_true, beq_iff_eq, h, Bool.and_true] at hx
    obtain ⟨⟨⟨v, ht⟩, hp⟩, e⟩ := hx
    simp only [Table.Allowed, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨⟨v, ht⟩, fun p hm => ?_⟩
    rw [admits_asExperience p f x e]
    exact List.all_eq_true.1 hp p hm
  · simp only [Table.Allowed, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy
    obtain ⟨⟨_, ht⟩, hp⟩ := hy
    simp only [Allowed, Table.Allowed, Bool.and_eq_true, beq_iff_eq, h, Bool.and_true,
      List.all_eq_true]
    refine ⟨⟨⟨by simp, ?_⟩, fun p hm => ?_⟩, trivial⟩
    · rw [(admits_felt_irrelevant t .agencySuffices f y _).1]; exact ht
    · rw [← admits_asExperience p f _ rfl, (admits_felt_irrelevant t p f y _).2]
      exact hp p hm

/-- So the gap closes: with the fact, the position that only felt experience
counts gives, entity by entity, the verdicts of the position that experience
counts. -/
theorem feltView_with_the_fact (t : Theory) (a : Account) (f : Facts) (s : Signs)
    (h : a.holds s = true) :
    verdict' t a feltView f s (·.status) = verdict t experienceView f (·.status) :=
  felt_reads_as_experience t a feltView f s h

/-- Without the fact it denies status to everything, whatever it experiences. -/
theorem feltView_without_the_fact (t : Theory) (a : Account) (f : Facts) (s : Signs)
    (h : a.holds s = false) :
    verdict' t a feltView f s (·.status) = .no := by
  obtain ⟨al, w, i, m, g⟩ := f
  unfold verdict' verdictOf Allowed
  rw [h]
  cases t <;> cases al <;> cases w <;> cases i <;> cases m <;> cases g <;> decide

/-! ### Neither half alone -/

def none' : Signs := ⟨false, false, false, false, false⟩

/-- Experience without valence: an adult by the workspace theory, lacking every
fact the accounts ask for. -/
theorem neutral_experience (a : Account) :
    verdict' .workspace a [] adult none' (·.experiences) = .yes ∧
    verdict' .workspace a [] adult none' (·.felt) = .no := by
  cases a <;> decide

/-- That being has status if experience suffices, and not if only felt
experience counts. -/
theorem where_the_two_views_part (a : Account) :
    verdict' .workspace a experienceView adult none' (·.status) = .yes ∧
    verdict' .workspace a feltView adult none' (·.status) = .no := by
  cases a <;> decide

/-- Every fact and no experience: nothing is felt. -/
theorem no_feeling_without_experience (t : Theory) (a : Account) (ps : List Principle)
    (f : Facts) (s : Signs) (x : Answer) (h : Allowed t a ps f s x = true)
    (e : x.experiences = false) : x.felt = false := by
  simp only [Allowed, Bool.and_eq_true, beq_iff_eq] at h
  simp [h.2, e]

/-! ### Where the accounts part -/

/-- The accounts agree about a being exactly when it has all the facts or none. -/
theorem accounts_agree_iff (s : Signs) :
    (∀ a b : Account, a.holds s = b.holds s) ↔
      s = ⟨true, true, true, true, true⟩ ∨ s = none' := by
  constructor
  · intro h
    have h1 := h .feltQuality .desire
    have h2 := h .feltQuality .evaluativism
    have h3 := h .feltQuality .reflexive
    have h4 := h .feltQuality .worldDirected
    obtain ⟨t, w, e, c, d⟩ := s
    simp only [Account.holds] at h1 h2 h3 h4
    subst h1 h2 h3 h4
    cases t <;> simp [none']
  · rintro (rfl | rfl) a b <;> cases a <;> cases b <;> rfl

/-- Two beings alike in every functional fact, told apart by felt quality and by
no other account. -/
theorem only_felt_quality_looks_past_function (s s' : Signs)
    (w : s.wanted = s'.wanted) (e : s.evaluates = s'.evaluates)
    (c : s.commandsSelf = s'.commandsSelf) (d : s.commandsWorld = s'.commandsWorld) :
    ∀ a : Account, a ≠ .feltQuality → a.holds s = a.holds s' := by
  intro a ha
  cases a <;> first | exact absurd rfl ha | assumption

/-! ### Agents that weigh options

Butlin and others suspect that conscious agents will have felt good and bad,
"since agents must evaluate options in order to select actions". The premise
below is one reading of that reason: weighing options is representing them as
good or bad, in experience. -/

def AgentsEvaluate (f : Facts) (s : Signs) : Prop := f.agent = true → s.evaluates = true

/-- With that premise and evaluativism, an agent that a theory makes conscious
is sentient. -/
theorem conscious_agent_feels (t : Theory) (f : Facts) (s : Signs)
    (conscious : t.experience f = true) (h : AgentsEvaluate f s)
    (agent : f.agent = true) :
    verdict' t .evaluativism [] f s (·.felt) = .yes := by
  have e : Account.holds .evaluativism s = true := h agent
  obtain ⟨al, w, i, m, g⟩ := f
  unfold verdict' verdictOf Allowed
  rw [e]
  revert conscious
  cases t <;> cases al <;> cases w <;> cases i <;> cases m <;> cases g <;> decide

/-- On each other account the premise is not enough. -/
theorem premise_alone_is_not_enough (a : Account) (h : a ≠ .evaluativism) :
    ∃ s, AgentsEvaluate adult s ∧
      verdict' .causalStructure a [] adult s (·.felt) = .no := by
  refine ⟨⟨false, false, true, false, false⟩, fun _ => rfl, ?_⟩
  cases a <;> first | exact absurd rfl h | decide

end Consciousness.Valence
