/-! §8: "an idea can be like nothing but an idea". -/

namespace Berkeley

/-- Whatever pattern the ideas stand in, things of any other kind can stand in
exactly it, provided they can be matched one to one. If likeness is sameness of
structure, what is not an idea can be like one. -/
theorem likeness_needs_more_than_structure {I M : Type} (R : I → I → Prop)
    (f : I → M) (g : M → I) (gf : ∀ i, g (f i) = i) :
    ∃ S : M → M → Prop, ∀ i j, S (f i) (f j) ↔ R i j :=
  ⟨fun a b => R (g a) (g b), fun i j => by simp only [gf]⟩

/-- If to be alike is to share a quality, the principle says exactly that no
quality of an idea belongs to anything else: the conclusion of §9 against
matter. It cannot be an independent reason for that conclusion. -/
theorem likeness_iff_no_shared_quality {T Q : Type} (idea : T → Prop)
    (has : T → Q → Prop) :
    (∀ i m, idea i → (∃ q, has i q ∧ has m q) → idea m) ↔
      (∀ q m, has m q → (∃ i, idea i ∧ has i q) → idea m) :=
  ⟨fun h _ m hm ⟨i, hi, hq⟩ => h i m hi ⟨_, hq, hm⟩,
    fun h i m hi ⟨q, hq, hm⟩ => h q m hm ⟨i, hi, hq⟩⟩

end Berkeley
