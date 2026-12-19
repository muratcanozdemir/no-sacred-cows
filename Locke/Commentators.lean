import Locke.Forensic

/-! What recent readings do with the brave officer. The positions are known to us
as `literature.md` says, several only through reviews. -/

namespace Locke

/-- Give up transitivity (Mackie, Strawson, LoLordo and Stuart are cited as doing
so): consciousness is then sufficient and necessary, pair by pair, and §18, §26
and §28 all hold of the general. -/
theorem nontransitive_keeps_consciousness :
    Sufficient officer (Direct officer) ∧ Necessary officer (Direct officer) ∧
      Direct officer 2 1 ∧ Direct officer 1 0 ∧ ¬ Direct officer 2 0 := by
  refine ⟨fun _ _ c => .inr (.inl c), fun _ _ d => d,
    .inr (.inl (.inl ⟨rfl, rfl⟩)), .inr (.inl (.inr ⟨rfl, rfl⟩)), ?_⟩
  simp [Direct, officer]

/-- The price: there are then no persons to count. No way of assigning each stage
a person makes "same person" come out as direct consciousness. -/
theorem nontransitive_no_persons {Person : Type} :
    ¬ ∃ f : Fin 3 → Person, ∀ x y, f x = f y ↔ Direct officer x y := by
  intro ⟨f, h⟩
  have h21 := (h 2 1).2 nontransitive_keeps_consciousness.2.2.1
  have h10 := (h 1 0).2 nontransitive_keeps_consciousness.2.2.2.1
  exact nontransitive_keeps_consciousness.2.2.2.2 ((h 2 0).1 (h21.trans h10))

/-- Strawson, as Uzgalis reports: a person's deeds are drawn from those of one
human being. Then no consciousness that crosses from one human to another can
suffice for identity, which is what the prince and cobbler need if the body
makes the man (§17). -/
theorem one_human_bound_stops_transfer {α Human : Type} {C P : α → α → Prop}
    (human : α → Human) (bound : ∀ x y, P x y → human x = human y)
    {cobbler prince : α} (recalls : C cobbler prince)
    (two : human cobbler ≠ human prince) : ¬ Sufficient C P :=
  fun s => two (bound _ _ (s _ _ recalls))

/-- Weinberg, as the reviews and SEP report: there is a fact of one continuing
consciousness beyond what is recalled. Wherever no chain joins two stages, what
is recalled leaves open whether that fact joins them. -/
theorem continuing_consciousness_underdetermined {α : Type} (C : α → α → Prop)
    {x y : α} (apart : ¬ Chain C x y) :
    ∃ P Q : α → α → Prop, Equivalence P ∧ Equivalence Q ∧
      Sufficient C P ∧ Sufficient C Q ∧ P x y ∧ ¬ Q x y :=
  ⟨fun _ _ => True, Chain C,
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    chain_equivalence C, fun _ _ _ => trivial, chain_sufficient C, trivial, apart⟩

end Locke
