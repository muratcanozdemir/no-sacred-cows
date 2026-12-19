/-! Longer forms of arguments, with each step the text gives. -/

namespace Berkeley

/-- §50. What accounts of nature use is figure and motion; those are ideas (§9,
§25); and matter cannot be said to produce an idea (§19). So whatever is
explained is explained by ideas and owes matter nothing. -/
theorem explained_without_matter {E Q : Type} (uses : E → Q → Prop) (idea material : Q → Prop)
    (mechanical : ∀ e q, uses e q → idea q) (not_both : ∀ q, idea q → ¬ material q) :
    ∀ e, ¬ ∃ q, uses e q ∧ material q :=
  fun e ⟨q, u, m⟩ => not_both q (mechanical e q u) m

/-- §101. The qualities of a sensible thing are ideas (§1), and there is nothing
in an idea that is not perceived (§25). -/
theorem nothing_hidden_in_ideas {Q : Type} (of idea perceived : Q → Prop)
    (collection : ∀ q, of q → idea q) (wholly : ∀ q, idea q → perceived q) :
    ¬ ∃ q, of q ∧ ¬ perceived q :=
  fun ⟨q, h, n⟩ => n (wholly q (collection q h))

/-- Intro.18. A general name stands indifferently for many particulars, and
particulars differ. So no one of them is its settled signification. -/
theorem no_one_settled_idea {Name I : Type} (general : Name → Prop) (stands : Name → I → Prop)
    (many : ∀ n, general n → ∃ a b, stands n a ∧ stands n b ∧ a ≠ b) {n : Name} (g : general n) :
    ¬ ∃ settled, ∀ i, stands n i → i = settled :=
  fun ⟨_, h⟩ =>
    let ⟨a, b, ha, hb, ne⟩ := many n g
    ne ((h a ha).trans (h b hb).symm)

end Berkeley
