/-
  Treatise 1.4.7, "Conclusion of this book": the dilemma of the understanding
  and the fancy, and the maxim "no refined or elaborate reasoning is ever to
  be received".

  Text: Treatise 1.4.7 (Project Gutenberg #4705), the paragraphs beginning "But
  on the other hand, if the consideration of these instances ...".

  Modelled: the maxim as a threshold on the depth of reasoning it admits, and
  Hume's charge that the maxim is "built on the preceding reasoning, which will
  be allowed to be sufficiently refined and metaphysical".
-/
namespace Hume.Co

/-- A policy admits an argument of a given depth iff the depth is below its
threshold: "reject refined reasoning" with the line drawn at `limit`. -/
def admits (limit depth : Nat) : Prop := depth < limit

instance (l d : Nat) : Decidable (admits l d) := inferInstanceAs (Decidable (_ < _))

/-- The depth of the argument that the sceptical conclusion (1.4.1: the
understanding, acting alone, subverts itself) rests on. Millican (2018) argues that
the 1.4.1 argument fails (see `Hume.Rf`), which would remove the first horn of the
dilemma; the model here takes 1.4.1 as Hume does in the Treatise. A named parameter, not
a number from the text. -/
structure Case where
  /-- depth of the reasoning that recommends the maxim -/
  maxim : Nat
  /-- depth of the reasoning that the understanding "subverts itself" -/
  scepticism : Nat

/-- The premise Hume states: the argument for the maxim is built on the
sceptical reasoning, so it is at least as deep. -/
def MaximBuiltOnScepticism (c : Case) : Prop := c.scepticism ≤ c.maxim

/-- A threshold *adopts* the maxim only if it admits the argument for it. -/
def Adopts (c : Case) (limit : Nat) : Prop := admits limit c.maxim

/-- Horn one: a threshold that adopts the maxim admits the sceptical argument
too, and so (by 1.4.1) subverts the understanding. -/
theorem adopting_admits_scepticism (c : Case) (h : MaximBuiltOnScepticism c)
    (limit : Nat) (ha : Adopts c limit) : admits limit c.scepticism := by
  unfold Adopts admits at ha
  unfold MaximBuiltOnScepticism at h
  unfold admits; omega

/-- Horn two: a threshold that excludes the sceptical argument cannot adopt the
maxim, since it excludes the argument for it: the maxim "contradicts itself". -/
theorem excluding_scepticism_refutes_maxim (c : Case) (h : MaximBuiltOnScepticism c)
    (limit : Nat) (he : ¬ admits limit c.scepticism) : ¬ Adopts c limit := by
  intro ha; exact he (adopting_admits_scepticism c h limit ha)

/-- So with the premise, no threshold both adopts the maxim and keeps the
understanding intact: "a false reason or none at all". -/
theorem no_stable_threshold (c : Case) (h : MaximBuiltOnScepticism c) :
    ∀ limit, Adopts c limit → admits limit c.scepticism :=
  adopting_admits_scepticism c h

/-- The premise is what the dilemma turns on. If the argument for the maxim
were shallower than the sceptical reasoning, a threshold between them would
adopt the maxim and exclude scepticism (the premise fails; the dilemma does
not follow). A counterexample with maxim depth 1 and scepticism depth 3. -/
theorem without_the_premise_a_threshold_exists :
    ∃ c : Case, ¬ MaximBuiltOnScepticism c ∧ ∃ limit, Adopts c limit ∧ ¬ admits limit c.scepticism :=
  ⟨⟨1, 3⟩, by simp [MaximBuiltOnScepticism], 2,
    by simp [Adopts, admits], by simp [admits]⟩

end Hume.Co
