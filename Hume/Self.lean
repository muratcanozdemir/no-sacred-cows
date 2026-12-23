import Hume.World

/-! *Treatise* 1.4.6 (Gutenberg 4705, lines 8945-9357): personal identity.

Hume's account: the mind is a bundle of perceptions; "identity" is a quality we
attribute because of an easy transition of the imagination along resemblance and
causation; memory "does not so much produce as discover personal identity" by showing
the causal chain, which reaches past what is remembered; and questions about when the
relations cease to give identity "can never possibly be decided". -/

namespace Hume.S

/-- Moments of one stream of perceptions, numbered. -/
abbrev Moment := Nat

/-- Memory reaches back `w` moments and no further: the moment `i` recalls `j`. -/
def recalls (w : Nat) (i j : Moment) : Prop := j < i ∧ i - j ≤ w

/-- The causal relation: each moment is produced by the one before. -/
def caused (i j : Moment) : Prop := j + 1 = i

/-- Identity by causal chain: `i` is the same person as `j` if a chain of causes
runs between them (`j ≤ i`). -/
def sameByCause (i j : Moment) : Prop := j ≤ i

/-- Memory alone is not transitive. A recalls B and B recalls C but A does not recall C:
Reid's objection to Locke, in Hume's setting. -/
theorem memory_not_transitive :
    ∃ a b c : Moment, recalls 2 a b ∧ recalls 2 b c ∧ ¬ recalls 2 a c :=
  ⟨4, 2, 0, by simp [recalls], by simp [recalls], by simp [recalls]⟩

/-- Identity through the chain of causes is transitive, since it is order. -/
theorem cause_transitive (i j k : Moment) (h₁ : sameByCause i j) (h₂ : sameByCause j k) :
    sameByCause i k :=
  Nat.le_trans h₂ h₁

/-- "Memory does not so much produce as discover personal identity": identity by cause
reaches moments that memory does not, "how few of our past actions are there, of which
we have any memory". Whatever the reach of memory, some earlier moment is not recalled
and is the same person. -/
theorem identity_outruns_memory (w : Nat) :
    ∃ i j : Moment, sameByCause i j ∧ ¬ recalls w i j :=
  ⟨0, 0, Nat.le_refl 0, by simp [recalls]⟩

/-- And not only the trivial case: a moment further back than memory reaches. -/
theorem identity_outruns_memory_far (w : Nat) :
    ∃ i j : Moment, j < i ∧ sameByCause i j ∧ ¬ recalls w i j :=
  ⟨w + 1, 0, Nat.succ_pos w, by simp [sameByCause], by simp [recalls]⟩

/-- If identity were memory, it would be intransitive, which identity is not. So memory
cannot be what identity consists in, if identity is to be a transitive relation. This
is Hume's reason to make causation the chief tie, and memory its discoverer. -/
theorem memory_cannot_be_identity :
    ¬ ∀ a b c : Moment, recalls 2 a b → recalls 2 b c → recalls 2 a c := by
  intro h
  obtain ⟨a, b, c, h₁, h₂, h₃⟩ := memory_not_transitive
  exact h₃ (h a b c h₁ h₂)

/-! #### Verbal disputes: no standard for when the relations lose their title -/

/-- Take identity to hold between consecutive states when they are alike in at least
`τ` places. For the drift of `Hume.W.drift`, whether the whole succession is one thing
depends entirely on `τ`: at three it is, at four it is not, and nothing in the
relations themselves says which. -/
theorem identity_depends_on_threshold :
    (∀ i, i < 4 → 3 ≤ Hume.D.sim (Hume.W.drift.getD i []) (Hume.W.drift.getD (i + 1) [])) ∧
    ¬ (∀ i, i < 4 → 4 ≤ Hume.D.sim (Hume.W.drift.getD i []) (Hume.W.drift.getD (i + 1) [])) := by
  decide

/-- And the ends of the succession which passes at three share nothing. -/
theorem threshold_three_joins_unlike_ends :
    Hume.D.sim (Hume.W.drift.getD 0 []) (Hume.W.drift.getD 4 []) = 0 :=
  Hume.W.ends_unlike

end Hume.S
