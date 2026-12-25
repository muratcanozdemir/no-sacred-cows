/-! Kleiner and Hoel, "Falsification and Consciousness" (arXiv 2004.03541v3),
§4: a theory on which inference and prediction data are strictly dependent is
"either already falsified or empirically unfalsifiable" (Theorem 4.3).
Definition 4.2 quantifies over all possible datasets; here those are the whole
type `O`, and the datasets that occur in experiments are `occurs`. -/

namespace Consciousness.Falsification

/-- The prediction is made from one part of a dataset, the inference from
another. -/
structure Setup (O I R X : Type) where
  predContent : O → I
  inferContent : O → R
  pred : I → X → Prop
  infer : R → X
  occurs : O → Prop

variable {O I R X : Type} (s : Setup O I R X)

/-- Definition 2.1: the inferred experience is not among those predicted. -/
def Falsifies (o : O) : Prop := ¬ s.pred (s.predContent o) (s.infer (s.inferContent o))

def AlreadyFalsified : Prop := ∃ o, s.occurs o ∧ Falsifies s o

/-- Definition 4.1: no falsification over all possible datasets. -/
def Unfalsifiable : Prop := ∀ o, ¬ Falsifies s o

/-- Definition 4.2. -/
def StrictlyDependent : Prop := ∃ f : R → I, ∀ o, s.predContent o = f (s.inferContent o)

/-- The premise the proof appears to use: every possible report occurs. -/
def EveryReportOccurs : Prop := ∀ o, ∃ o', s.occurs o' ∧ s.inferContent o' = s.inferContent o

/-- Theorem 4.3 with that premise. -/
theorem falsified_or_unfalsifiable (dep : StrictlyDependent s) (all : EveryReportOccurs s) :
    AlreadyFalsified s ∨ Unfalsifiable s := by
  by_cases h : AlreadyFalsified s
  · exact .inl h
  refine .inr fun o bad => ?_
  obtain ⟨f, hf⟩ := dep
  obtain ⟨o', occ, same⟩ := all o
  refine h ⟨o', occ, fun good => bad ?_⟩
  rwa [hf, same, ← hf] at good

/-- Two possible reports, of which only `true` occurs; the theory predicts
`true` whatever is reported, from constant prediction data. -/
def oneReport : Setup Bool Unit Bool Bool :=
  ⟨fun _ => (), id, fun _ x => x = true, id, (· = true)⟩

/-- Without the premise the disjunction fails. -/
theorem neither_without_it :
    StrictlyDependent oneReport ∧ ¬ AlreadyFalsified oneReport ∧ ¬ Unfalsifiable oneReport :=
  ⟨⟨fun _ => (), fun _ => rfl⟩, fun ⟨_, occ, bad⟩ => bad occ,
    fun h => h false Bool.false_ne_true⟩

/-- The other reading of the proof, on which any prediction content can meet any
report: then strict dependence allows only one prediction content. -/
theorem all_pairings_force_constant (dep : StrictlyDependent s)
    (pairs : ∀ a b : O, ∃ c, s.predContent c = s.predContent a ∧
      s.inferContent c = s.inferContent b) :
    ∀ a b : O, s.predContent a = s.predContent b := by
  obtain ⟨f, hf⟩ := dep
  intro a b
  obtain ⟨c, hp, hi⟩ := pairs a b
  rw [← hp, hf, hi, ← hf]

end Consciousness.Falsification
