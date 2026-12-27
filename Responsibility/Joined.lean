import Consciousness.Table

/-! Who can be blamed, joined to who is owed. The consciousness unit’s theories
and principles of status are kept, and a question is added: is this being
accountable for this act?

`knew` and `controlled` are facts about the act, not about the being. -/

namespace Responsibility.Joined

open Consciousness.Table

structure Act where
  knew : Bool
  controlled : Bool

inductive Premise
  /-- List: agency with knowledge and control is enough. -/
  | agencyKnowingSuffices
  /-- Knowledge and control, and an agent to have them, are needed. -/
  | knowingNecessary
  /-- Levy, as King and Carruthers report: the agent must be aware, read here as
  the information being in a global workspace. -/
  | awarenessNecessary
  /-- Sparrow: whoever is responsible can be punished, so can suffer. -/
  | sufferingNecessary
  deriving DecidableEq

def Premise.admits : Premise → Facts → Act → Answer → Bool → Bool
  | .agencyKnowingSuffices, f, x, _, acc => !(f.agent && x.knew && x.controlled) || acc
  | .knowingNecessary, f, x, _, acc => !acc || (f.agent && x.knew && x.controlled)
  | .awarenessNecessary, f, _, _, acc => !acc || f.workspace
  | .sufferingNecessary, _, _, a, acc => !acc || a.felt

/-- The answers a theory of experience, principles of status and premises about
accountability allow together. -/
def Allows (t : Theory) (ps : List Principle) (rs : List Premise) (f : Facts) (x : Act)
    (a : Answer) (acc : Bool) : Prop :=
  Allowed t ps f a = true ∧ ∀ r ∈ rs, r.admits f x a acc = true

/-- The premises rule out a being that is accountable and owed nothing. -/
def NoneAccountableUnowed (t : Theory) (ps : List Principle) (rs : List Premise) : Prop :=
  ∀ f x a, Allows t ps rs f x a true → a.status = true

/-- The three ways of ruling it out. -/
def Bars (t : Theory) (ps : List Principle) (rs : List Premise) : Prop :=
  Principle.agencySuffices ∈ ps ∧ Premise.knowingNecessary ∈ rs ∨
  Premise.sufferingNecessary ∈ rs ∧
    (Principle.feltSuffices ∈ ps ∨ Principle.experienceSuffices ∈ ps) ∨
  t = .workspace ∧ Premise.awarenessNecessary ∈ rs ∧ Principle.experienceSuffices ∈ ps

theorem bars_suffice {t ps rs} (h : Bars t ps rs) : NoneAccountableUnowed t ps rs := by
  intro f x a ⟨ha, hr⟩
  simp only [Allowed, Bool.and_eq_true, List.all_eq_true] at ha
  obtain ⟨⟨hfelt, ht⟩, hp⟩ := ha
  rcases h with ⟨hag, hk⟩ | ⟨hs, hf | he⟩ | ⟨rfl, haw, he⟩
  · have h1 := hr _ hk
    have h2 := hp _ hag
    simp [Premise.admits] at h1
    simp [Principle.admits, h1] at h2
    exact h2
  · have h1 := hr _ hs
    have h2 := hp _ hf
    simp [Premise.admits] at h1
    simpa [Principle.admits, h1] using h2
  · have h1 := hr _ hs
    have h2 := hp _ he
    simp [Premise.admits] at h1
    simp [h1] at hfelt
    simpa [Principle.admits, hfelt] using h2
  · have h1 := hr _ haw
    have h2 := hp _ he
    simp [Premise.admits] at h1
    simp [Theory.admits, h1] at ht
    simpa [Principle.admits, ht] using h2

/-- **There are no other ways.** Where none of the three holds, some being on
these theories is accountable for some act and owed nothing. -/
theorem bars_needed {t ps rs} (h : NoneAccountableUnowed t ps rs) : Bars t ps rs := by
  apply Classical.byContradiction
  intro hb
  simp only [Bars, not_or, not_and] at hb
  obtain ⟨hag, hsuf, haw⟩ := hb
  -- the being to try: alive, with whatever the premises ask and no more
  let sf : Bool := decide (Premise.sufferingNecessary ∈ rs)
  let aw : Bool := decide (Premise.awarenessNecessary ∈ rs)
  let ag : Bool := decide (Principle.agencySuffices ∉ ps)
  have key : ∀ e : Bool, (sf = true → e = true) →
      (e = true → Principle.experienceSuffices ∉ ps) → ∀ f : Facts, f.agent = ag →
      (aw = true → f.workspace = true) → t.admits f ⟨e, sf, false⟩ = true → False := by
    intro e hse hex f hfa hfw hth
    have hallow : Allows t ps rs f ⟨ag, ag⟩ ⟨e, sf, false⟩ true := by
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [Allowed, Bool.and_eq_true, List.all_eq_true]
        refine ⟨⟨?_, hth⟩, fun p hp => ?_⟩
        · cases hsf : sf
          · rfl
          · simp [hse hsf]
        · cases p
          · cases he : e
            · rfl
            · exact absurd hp (hex he)
          · rfl
          · cases hsf : sf
            · rfl
            · have hs : Premise.sufferingNecessary ∈ rs := of_decide_eq_true hsf
              exact absurd hp (hsuf hs).1
          · rfl
          · have : ag = false := decide_eq_false (fun h => h hp)
            simp [Principle.admits, hfa, this]
      · cases r
        · simp [Premise.admits]
        · have : ag = true := decide_eq_true fun hp => hag hp hr
          simp [Premise.admits, hfa, this]
        · have : aw = true := decide_eq_true hr
          simp [Premise.admits, hfw this]
        · have : sf = true := decide_eq_true hr
          simp [Premise.admits, this]
    exact Bool.noConfusion (h f ⟨ag, ag⟩ _ hallow)
  have noexp : sf = true → Principle.experienceSuffices ∉ ps := fun hsf hp =>
    (hsuf (of_decide_eq_true hsf)).2 hp
  cases t
  · -- the workspace theory: experience goes with the workspace
    by_cases hx : sf = true ∨ aw = true
    · have hex : Principle.experienceSuffices ∉ ps := by
        rcases hx with hsf | haw'
        · exact noexp hsf
        · exact haw rfl (of_decide_eq_true haw')
      exact key true (fun _ => rfl) (fun _ => hex) ⟨true, true, true, true, ag⟩ rfl (fun _ => rfl) rfl
    · simp only [not_or, Bool.not_eq_true] at hx
      exact key false (by simp [hx.1]) (by simp) ⟨true, false, true, true, ag⟩ rfl
        (by simp [hx.2]) rfl
  · exact key sf id noexp ⟨true, true, sf, true, ag⟩ rfl (fun _ => rfl) (by simp [Theory.admits])
  · exact key sf id noexp ⟨true, true, true, true, ag⟩ rfl (fun _ => rfl) (by simp [Theory.admits])
  · exact key sf id noexp ⟨true, true, true, sf, ag⟩ rfl (fun _ => rfl) (by simp [Theory.admits])

theorem none_accountable_unowed_iff (t : Theory) (ps : List Principle) (rs : List Premise) :
    NoneAccountableUnowed t ps rs ↔ Bars t ps rs :=
  ⟨bars_needed, bars_suffice⟩

/-- The other way round is never ruled out: whatever the premises, someone can be
owed and not accountable for what it did unknowingly. -/
theorem owed_not_accountable (t : Theory) (ps : List Principle) (rs : List Premise) :
    ∃ f x a, Allows t ps rs f x a false ∧ a.status = true := by
  refine ⟨adult, ⟨false, false⟩, ⟨true, true, true⟩, ⟨?_, fun r _ => ?_⟩, rfl⟩
  · simp only [Allowed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨by cases t <;> rfl, by cases t <;> rfl⟩, fun p _ => ?_⟩
    cases p <;> cases t <;> rfl
  · cases r <;> rfl

end Responsibility.Joined
