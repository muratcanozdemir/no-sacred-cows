/-
  Proportioning cause to effect (Enquiry 11; Dialogues V), with Beaudoin's
  addendum and Swinburne's objections.

  Read: Beaudoin, "On Some Criticisms of Hume's Principle of Proportioning
  Cause to Effect", Philo 2 (1999), in full. Swinburne (1968, 1979) is cited at
  second hand through it.

  An effect needs a power level; a cause is described by the level we ascribe.
-/
namespace Hume.Pr

/-- The least power we may ascribe to a cause known only through effects that
need these levels: the greatest requirement. -/
def least (needs : List Nat) : Nat := needs.foldl max 0

theorem least_covers (needs : List Nat) : ∀ n ∈ needs, n ≤ least needs := by
  suffices h : ∀ (acc : Nat) (l : List Nat), (∀ n ∈ l, n ≤ l.foldl max acc) ∧ acc ≤ l.foldl max acc by
    intro n hn; exact (h 0 needs).1 n hn
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have := ih (max acc x)
    simp only [List.foldl_cons]
    refine ⟨?_, Nat.le_trans (Nat.le_max_left _ _) this.2⟩
    intro n hn
    simp at hn
    rcases hn with rfl | hn
    · exact Nat.le_trans (Nat.le_max_right _ _) this.2
    · exact this.1 n hn

/-- More known effects never lower the least power ascribed (Beaudoin: the
totality of a cause's effects may license more than one effect does). -/
theorem more_effects_never_lower (needs : List Nat) (k : Nat) :
    least needs ≤ least (k :: needs) := by
  have h := least_covers (k :: needs)
  unfold least at *
  have : ∀ (l : List Nat) (acc b : Nat), acc ≤ b → (∀ n ∈ l, n ≤ b) → l.foldl max acc ≤ b := by
    intro l; induction l with
    | nil => intro acc b h _; simpa using h
    | cons x xs ih =>
      intro acc b hab hl
      simp only [List.foldl_cons]
      exact ih _ _ (by have := hl x (by simp); omega) (fun n hn => hl n (by simp [hn]))
  have hk : ∀ n ∈ needs, n ≤ (k :: needs).foldl max 0 := fun n hn => h n (by simp [hn])
  exact this needs 0 _ (Nat.zero_le _) hk

/-- Beaudoin's addendum: background knowledge about this *sort* of effect may
license more. Ascribe the least, or the typical when the sort is known. -/
def ascribe (needs : List Nat) (typical : Option Nat) : Nat :=
  match typical with
  | none => least needs
  | some t => max t (least needs)

/-- With nothing known of the kind, exactly the least is ascribed (God, known
only through his productions). -/
theorem unknown_kind_gives_least (needs : List Nat) : ascribe needs none = least needs := rfl

/-- With a known kind (the footprint: two feet), at least the typical level is
ascribed, and never less than the requirements. -/
theorem known_kind_licenses_more (needs : List Nat) (t : Nat) :
    t ≤ ascribe needs (some t) ∧ least needs ≤ ascribe needs (some t) := by
  simp only [ascribe]; omega

/-- The balance: an exact balance bounds from both sides; it is the equality
constraint, not proportioning, that gives "no more". -/
theorem balance_is_exact (left right : Nat) (h : left = right) : right ≤ left ∧ left ≤ right :=
  ⟨by omega, by omega⟩

/-! ### Swinburne's second objection: simplicity as independent information

Two hypotheses, `T` (unlimited power) and `L` (some limit), both of which
entail the observed effect (likelihood 1 each, since the effect needs only a
finite level and both exceed it). Posterior weight is prior times likelihood. -/

def posterior (prior lik : Nat) : Nat := prior * lik

/-- If both hypotheses make the effect equally likely, the posterior order is the
prior order: whatever favours `T` over `L` is exactly the prior. -/
theorem equal_likelihood_leaves_the_prior (pT pL lik : Nat) (hlik : 0 < lik) :
    posterior pT lik < posterior pL lik ↔ pT < pL := by
  unfold posterior; exact Nat.mul_lt_mul_right hlik

/-- So Swinburne's conclusion that omnipotence is more probable is the premise
that simplicity gives `T` a higher prior, not a result of the design argument;
and the premise is one a rival need not grant: a prior with `L` above `T` is
consistent with all the evidence. -/
theorem simplicity_is_the_premise : ∃ pT pL : Nat, posterior pL 1 > posterior pT 1 := ⟨1, 2, by decide⟩

end Hume.Pr
