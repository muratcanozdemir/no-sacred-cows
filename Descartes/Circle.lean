import Descartes.Basic

/-! The circle. Which things are certain, when certainty is only what can be got
from what is certain without argument. -/

namespace Descartes.Circle

/-- The premises of the proofs of God, the conclusion that God exists and does not
deceive, the rule of truth, and what I remember having proved. `memory` is the
reliability of memory. -/
inductive Item | premises | god | rule | remembered | memory
  deriving DecidableEq

/-- Arnauld's circle: the premises are certain by the rule, the rule by God, God
by the premises. -/
def rules : List (List Item × Item) :=
  [([.rule], .premises), ([.premises], .god), ([.god], .rule), ([.rule, .memory], .remembered)]

/-- With nothing certain on its own, nothing on the circle is certain. -/
theorem needs_a_start : ∀ i, ¬ Got rules (fun _ => False) i :=
  Got.empty (fun _ => id) (by decide)

/-- One member certain on its own is enough for all three: the premises, while
attended to (Van Cleve); God, seen without argument (Newman and Nelson); or the
rule itself, by the natural light. -/
theorem any_one (base : Item → Prop) (h : base .premises ∨ base .god ∨ base .rule) :
    Got rules base .premises ∧ Got rules base .god ∧ Got rules base .rule := by
  have p : Got rules base .rule → Got rules base .premises := fun r =>
    .step (ps := [.rule]) (by decide) fun q hq => List.mem_singleton.1 hq ▸ r
  have g : Got rules base .premises → Got rules base .god := fun r =>
    .step (ps := [.premises]) (by decide) fun q hq => List.mem_singleton.1 hq ▸ r
  have u : Got rules base .god → Got rules base .rule := fun r =>
    .step (ps := [.god]) (by decide) fun q hq => List.mem_singleton.1 hq ▸ r
  rcases h with h | h | h
  · exact ⟨.base h, g (.base h), u (g (.base h))⟩
  · exact ⟨p (u (.base h)), .base h, u (.base h)⟩
  · exact ⟨p (.base h), g (p (.base h)), .base h⟩

/-- God does not by himself make remembered proofs certain: memory has to be
certain besides. -/
theorem remembered_needs_memory :
    ¬ Got rules (fun i => i = .premises) .remembered := by
  intro h
  have closed : ∀ i, Got rules (fun i => i = .premises) i → i ≠ .memory ∧ i ≠ .remembered := by
    intro i hi
    induction hi with
    | base b => subst b; decide
    | @step ps c mem _ ih =>
      simp [rules] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · decide
      · decide
      · decide
      · exact absurd rfl (ih .memory (by simp)).1
  exact (closed _ h).2 rfl

/-- One round of drawing conclusions. -/
def step (held : List Item) : List Item :=
  held ++ (rules.filter fun r => r.1.all held.contains).map Prod.snd

/-- Four rounds, one for each rule. -/
def closure (base : List Item) : List Item := step (step (step (step base)))

/-- The computed list is what can be got, wherever no rule leads out of it. -/
theorem got_iff (base : List Item)
    (closed : ∀ r ∈ rules, (∀ p ∈ r.1, p ∈ closure base) → r.2 ∈ closure base) (i : Item) :
    Got rules (· ∈ base) i ↔ i ∈ closure base := by
  have sound : ∀ held : List Item, (∀ p ∈ held, Got rules (· ∈ base) p) →
      ∀ p ∈ step held, Got rules (· ∈ base) p := by
    intro held all p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact all p hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨mem, met⟩ := List.mem_filter.1 hr
      exact .step mem fun q hq => all q (List.contains_iff_mem.1 (List.all_eq_true.1 met q hq))
  have grows : ∀ (held : List Item) p, p ∈ held → p ∈ step held :=
    fun _ _ h => List.mem_append_left _ h
  constructor
  · intro h
    induction h with
    | base b => exact grows _ _ (grows _ _ (grows _ _ (grows _ _ b)))
    | step mem _ ih => exact closed _ mem ih
  · exact sound _ (sound _ (sound _ (sound _ fun _ h => .base h))) i

/-- What the thinker has to go on does not differ between a world made by a
veracious God and one that only seems so. Then no argument made of what is thus
had can rule the second out. -/
theorem inside_cannot_exclude {W E : Type} (seen : W → E) (proved : E → Prop) (veracious demon : W)
    (same : seen demon = seen veracious) (h : proved (seen veracious)) : proved (seen demon) :=
  same ▸ h

end Descartes.Circle
