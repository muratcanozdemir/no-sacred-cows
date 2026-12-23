import Hume.Dialogues

/-! *Dialogues* Part X (Gutenberg 4583, lines 2219-2590): the problem of evil.

Two things, set as models. Epicurus's questions: with power, will and evil all
granted, no world is left, unless something is added; and the addition (a greater
good that needs the evil) makes them consistent. And Philo's last point: "a mere
possible compatibility is not sufficient. You must prove these pure, unmixed
attributes from the present mixed phenomena". -/

namespace Hume.E

/-- A world has some good and some evil, in units. Its value is the good less the
evil, counted as zero when the evil exceeds it. -/
structure World where
  good : Nat
  evil : Nat
  deriving DecidableEq

def World.value (w : World) : Nat := w.good - w.evil

/-! #### Epicurus -/

/-- The three granted: able to prevent evil, willing to, and evil there is. With the
bridge that what is able and willing is done, they cannot stand together. -/
theorem epicurus (able willing evil : Prop) (bridge : able → willing → ¬ evil) :
    ¬ (able ∧ willing ∧ evil) :=
  fun ⟨a, w, e⟩ => bridge a w e

/-- The bridge reads "willing to prevent evil" as willing to prevent it whatever
else is lost. A benevolent power that chooses the world of greatest value, among
worlds it can bring about, may choose one with evil in it, if the evil comes with
more good: the world with `good = 10, evil = 3` against `good = 2, evil = 0`. -/
theorem best_world_may_have_evil :
    let worlds : List World := [⟨2, 0⟩, ⟨10, 3⟩]
    ∃ best ∈ worlds, (∀ w ∈ worlds, w.value ≤ best.value) ∧ 0 < best.evil := by
  decide

/-- So Epicurus's bridge needs a premise: that no world with the evil is better than
every world without it. -/
theorem bridge_needs_no_greater_good :
    ∃ worlds : List World, ∃ best ∈ worlds,
      (∀ w ∈ worlds, w.value ≤ best.value) ∧ 0 < best.evil :=
  ⟨[⟨2, 0⟩, ⟨10, 3⟩], ⟨10, 3⟩, by decide, by decide, by decide⟩

/-! #### Compatibility is not support -/

/-- The weight of a hypothesis after the phenomena: its prior times how likely the
phenomena were on it. (Hume.D.weightMind is the same product.) -/
theorem compatible_not_supported (prior lb li : Nat) (hp : 0 < prior)
    (h : lb < li) : Hume.D.weightMind prior lb < Hume.D.weightMind prior li :=
  Hume.D.likelihood_breaks_tie prior li lb hp h

/-- Philo's point in numbers. A benevolent maker is compatible with the mixed
phenomena (likelihood one), an indifferent one makes them more likely (five). With
equal priors the compatible hypothesis is the weaker. -/
theorem mixed_phenomena_favour_indifference :
    Hume.D.weightMind 1 1 < Hume.D.weightMind 1 5 := by decide

/-- Cleanthes's reply, that the evil is overbalanced elsewhere, adds a hypothesis
that no phenomenon supports: with the afterlife credited at likelihood zero from
experience it contributes nothing to the weight. -/
theorem afterlife_adds_no_weight (prior : Nat) : Hume.D.weightMind prior 0 = 0 := by
  simp [Hume.D.weightMind]

end Hume.E
