import Hume.Basic

/-! Sections I to III: the task, the origin of ideas, association. -/

namespace Hume.H1

/-- §1 ¶7. Past failure does not show that the next attempt will fail. -/
theorem a1 (n : Nat) : ∃ tries : History, (∀ i, i < n → tries i = false) ∧ tries n = true :=
  extend n (fun _ => false) true

/-- §1 ¶8. Distinct operations of the mind can be told apart by reflection, if
reflection never presents two of them alike. -/
theorem a2 {Op Look : Type} (reflect : Op → Look)
    (transparent : ∀ x y, reflect x = reflect y → x = y) (x y : Op) (hne : x ≠ y) :
    reflect x ≠ reflect y :=
  fun h => hne (transparent x y h)

/-- Without that premise, two distinct operations can look the same. -/
inductive Op | remembering | imagining
  deriving DecidableEq

/-- What reflection reports of an operation: how lively it is. -/
def feel : Op × Nat → Nat := Prod.snd

/-- Without that premise, two distinct operations can look the same: a faint
memory and a lively imagining, both at liveliness 3. -/
theorem a2_needs_transparency :
    ∃ x y : Op × Nat, x ≠ y ∧ feel x = feel y :=
  ⟨(.remembering, 3), (.imagining, 3), by decide, rfl⟩

/-- §1 ¶10. If anything very obvious would have been found, what was not found
was not very obvious. -/
theorem a3 {T : Type} (obvious found : T → Prop) (wouldFind : ∀ t, obvious t → found t)
    (t : T) (missed : ¬ found t) : ¬ obvious t :=
  fun h => missed (wouldFind t h)

end Hume.H1

namespace Hume.H2

/-- §2 ¶11. "The most lively thought is still inferior to the dullest
sensation", except in disease and madness. A single mad thought livelier than
some sensation leaves no degree of vivacity that separates the two. -/
theorem a1_needs_health {P : Type} (idea : P → Prop) (vivacity : P → Nat) (mad dull : P)
    (hm : idea mad) (hd : ¬ idea dull) (lively : vivacity dull < vivacity mad) :
    ¬ ∃ threshold, ∀ p, idea p ↔ vivacity p < threshold := by
  intro ⟨t, h⟩
  have h1 := (h mad).1 hm
  exact hd ((h dull).2 (by omega))

/-- Ideas built from simple materials by compounding. -/
inductive Idea (Simple : Type) where
  | copy (s : Simple)
  | join (x y : Idea Simple)

def Idea.parts {S : Type} : Idea S → List S
  | .copy s => [s]
  | .join x y => x.parts ++ y.parts

def Idea.From {S : Type} (sensed : S → Prop) : Idea S → Prop
  | .copy s => sensed s
  | .join x y => x.From sensed ∧ y.From sensed

/-- §2 ¶13. Compounding adds no material: a golden mountain contains nothing that
gold and a mountain did not. -/
theorem a2 {S : Type} (sensed : S → Prop) (i : Idea S) (h : i.From sensed) :
    ∀ s, s ∈ i.parts → sensed s := by
  induction i with
  | copy t =>
    intro s hs
    rw [Idea.parts, List.mem_singleton] at hs
    exact hs ▸ h
  | join x y ihx ihy =>
    intro s hs
    rcases List.mem_append.1 hs with h' | h'
    · exact ihx h.1 s h'
    · exact ihy h.2 s h'

/-- ¶13 also names augmenting and diminishing, which compounding does not cover.
A degree one above a degree met need not have been met: the step is new material
unless a higher degree of a quality met counts as the same material. ¶16's shade
is such a case. -/
theorem a2_needs_no_new_degree :
    ∃ (met_ : Nat → Prop) (degree : Nat), met_ degree ∧ ¬ met_ (degree + 1) :=
  ⟨fun d => d ≠ 5, 4, by decide, by decide⟩

/-- §2 ¶14. Every idea surveyed so far was copied, and the next one need not be. -/
theorem a3_needs_projection (n : Nat) :
    ∃ copied : History, (∀ i, i < n → copied i = true) ∧ copied n = false :=
  extend n (fun _ => true) false

/-- §2 ¶15. No sense, no idea: it follows if ideas have no source but the sense. -/
theorem a4 {S : Type} (organ impression idea : S → Prop)
    (senses : ∀ s, impression s → organ s) (copy : Copy idea impression)
    (s : S) (blind : ¬ organ s) : ¬ idea s :=
  fun h => blind (senses s (copy s h))

/-- The observed pattern alone does not give it: an organ could produce ideas and
impressions side by side, neither copied from the other. -/
structure Case where
  organ : Bool
  stimulated : Bool

/-- An organ that produces ideas without being stimulated: the phantom limb, the
dream. There is an idea and no impression it copies. -/
theorem a4_needs_direction :
    ∃ (c : Case) (organ impression idea : Case → Prop),
      (∀ s, ¬ organ s → ¬ impression s ∧ ¬ idea s) ∧ ¬ Copy idea impression ∧ idea c ∧ ¬ impression c := by
  refine ⟨⟨true, false⟩, fun s => s.organ = true, fun s => s.organ = true ∧ s.stimulated = true,
    fun s => s.organ = true, fun s h => ⟨fun h' => h h'.1, fun h' => h h'⟩, ?_, rfl, ?_⟩
  · exact fun h => by simpa using h ⟨true, false⟩ rfl
  · simp

/-- §2 ¶16. The shades of one colour in order, all met but one. -/
def met (shade : Nat) : Prop := shade ≠ 5

/-- A shade that has been met, or lies between neighbours that have. -/
def Between (seen : Nat → Prop) (shade : Nat) : Prop :=
  seen shade ∨ (seen (shade - 1) ∧ seen (shade + 1))

theorem a5_refutes_copy : Between met 5 ∧ ¬ met 5 ∧ ¬ Copy (Between met) met := by
  have h : Between met 5 := Or.inr ⟨by unfold met; decide, by unfold met; decide⟩
  exact ⟨h, by simp [met], fun c => c 5 h rfl⟩

/-- The repair, ideas met or filled in between, keeps ¶15: who has met no shade
can form none. -/
theorem a5_between (seen : Nat → Prop) (blind : ∀ s, ¬ seen s) (s : Nat) : ¬ Between seen s :=
  fun h => h.elim (blind s) (fun h' => blind _ h'.1)

/-- §2 ¶17. No impression, so no idea: the test for empty terms. -/
theorem a6 {P : Type} (idea impression : P → Prop) (copy : Copy idea impression)
    (p : P) (none : ¬ impression p) : ¬ idea p :=
  fun h => none (copy p h)

/-- With the exception of ¶16 allowed, the test would condemn an idea we have. -/
theorem a6_needs_exceptionless : ∃ s, ¬ met s ∧ Between met s :=
  ⟨5, a5_refutes_copy.2.1, a5_refutes_copy.1⟩

end Hume.H2

namespace Hume.H3

/-- §3 ¶19. That every association met so far falls under the three principles
does not show that the next one does. -/
theorem a1 (n : Nat) :
    ∃ underThree : History, (∀ i, i < n → underThree i = true) ∧ underThree n = false :=
  extend n (fun _ => true) false

end Hume.H3
