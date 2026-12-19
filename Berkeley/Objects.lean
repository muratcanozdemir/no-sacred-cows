/-! §1 to §7: what sensible things are. -/

namespace Berkeley

/-- §2 needs a perceiver that is no idea. Ideas that perceive one another leave
every idea perceived and nothing else in the world. -/
theorem perceiver_needs_more :
    ∃ perceives : Nat → Nat → Prop, ∀ i, ∃ j, perceives j i :=
  ⟨fun j i => j = i + 1, fun i => ⟨i + 1, rfl⟩⟩

/-- §3's two senses of "exists" come apart where something might be perceived
and is not. -/
theorem percipi_needs_actual :
    ∃ (perceives might : Unit → Unit → Prop),
      (∀ m x, perceives m x → might m x) ∧ (∃ m x, might m x) ∧ ¬ ∃ m x, perceives m x :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ _ h => h.elim, ⟨(), (), trivial⟩,
    fun ⟨_, _, h⟩ => h⟩

/-- §4: we perceive sensible things, and whatever we perceive is an idea. -/
theorem objects_are_ideas {M X : Type} (perceives : M → X → Prop) (sensible idea : X → Prop)
    (seen : ∀ x, sensible x → ∃ m, perceives m x)
    (only : ∀ m x, perceives m x → idea x) : ∀ x, sensible x → idea x :=
  fun x h => let ⟨m, p⟩ := seen x h; only m x p

/-- If only what is *immediately* perceived need be an idea, and things may be
perceived through ideas, a thing need not be an idea. -/
theorem mediate_perception_refutes_identity :
    ∃ (immediate mediate : Bool → Prop) (idea : Bool → Prop),
      (∀ x, immediate x → idea x) ∧ (∃ x, mediate x ∧ ¬ idea x) :=
  ⟨(· = true), (· = false), (· = true), fun _ h => h, false, rfl, by decide⟩

/-- §6: if to exist is to be perceived, what no created spirit perceives, and
yet exists, is perceived by one that is not created. -/
theorem unperceived_by_us {M X : Type} (perceives : M → X → Prop) (created : M → Prop)
    (x : X) (percipi : ∃ m, perceives m x) (none : ∀ m, created m → ¬ perceives m x) :
    ∃ m, ¬ created m ∧ perceives m x :=
  let ⟨m, h⟩ := percipi
  ⟨m, fun c => none m c h, h⟩

/-- §7, §9: what has an idea perceives it, so nothing that does not perceive
has one. -/
theorem no_unthinking_support {S I : Type} (has perceives : S → I → Prop) (thinking : S → Prop)
    (having : ∀ s i, has s i → perceives s i) (mind : ∀ s i, perceives s i → thinking s)
    (s : S) (senseless : ¬ thinking s) (i : I) : ¬ has s i :=
  fun h => senseless (mind s i (having s i h))

end Berkeley
