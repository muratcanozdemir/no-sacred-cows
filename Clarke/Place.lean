import Clarke.Basic

/-! # Proposition VII by place

*Discourse* VII (1705; text in the early nineteenth-century reprint, read in the
part for VI and VII): "absolute necessity, in which there can be no variation in
any kind or degree, cannot be the ground of existence of a number of beings,
however similar and agreeing: because, without any other difference, even number
is itself a manifest deformity or inequality (if I may so speak) of efficiency or
causality". And VI: the self-existent being is "equally present ... to every
point of the boundless immensity, as if it were really all but one single point".

Fourth Reply to Leibniz (26 June 1716, tr. Bennett's edition): God could make
"two drops of water exactly alike. And if he did make them exactly alike, their
alikeness wouldn't turn them into a single drop of water! Their locations would
be different". So Clarke grants that two things may differ in number alone,
and finds the difference in place. The argument for one necessary being can then
use place, and not Leibniz's principle that distinct things differ in quality. -/

namespace Clarke
variable {α P : Type} (At : α → P → Prop)

/-- Distinct things differ in where they are. -/
def PlaceIndividuates : Prop := ∀ x y : α, x ≠ y → ∃ p, ¬ (At x p ↔ At y p)

/-- Prop. VI: the necessary being is at every place. -/
def Omnipresent (N : α → Prop) : Prop := ∀ x, N x → ∀ p, At x p

/-- Two necessary beings are one. -/
theorem one_by_place (N : α → Prop) (i : PlaceIndividuates At) (o : Omnipresent At N)
    {x y : α} (hx : N x) (hy : N y) : x = y :=
  Classical.byContradiction fun ne =>
    let ⟨p, h⟩ := i x y ne
    h ⟨fun _ => o y hy p, fun _ => o x hx p⟩

/-- It needs the individuation by place: two alike everywhere, unless distinct
things differ in place. -/
theorem uniqueness_needs_place :
    ∃ (At : Bool → Unit → Prop) (N : Bool → Prop),
      Omnipresent At N ∧ (∀ x, N x) ∧ ¬ PlaceIndividuates At :=
  ⟨fun _ _ => True, fun _ => True, fun _ _ _ => trivial, fun _ => trivial,
    fun i => let ⟨_, h⟩ := i true false (by decide); h ⟨fun _ => trivial, fun _ => trivial⟩⟩

/-- It needs that the necessary being is everywhere: otherwise two necessary
beings in two places. -/
theorem uniqueness_needs_omnipresence :
    ∃ (At : Bool → Bool → Prop) (N : Bool → Prop),
      PlaceIndividuates At ∧ (∀ x, N x) ∧ ¬ Omnipresent At N :=
  ⟨fun x p => x = p, fun _ => True,
    fun x y ne => ⟨x, fun h => ne (h.mp rfl).symm⟩, fun _ => trivial,
    fun o => by have := o true trivial false; cases this⟩

/-- Individuation by place does not assume that distinct things differ in
quality: two things with exactly the same qualities, at different places. This is
Clarke's reply to Leibniz, and it is why the proof does not beg Leibniz's
principle. -/
theorem place_not_quality :
    ∃ (At : Bool → Bool → Prop) (Q : Bool → Prop),
      PlaceIndividuates At ∧ (Q true ↔ Q false) ∧ true ≠ false :=
  ⟨fun x p => x = p, fun _ => True,
    fun x y ne => ⟨x, fun h => ne (h.mp rfl).symm⟩, Iff.rfl, by decide⟩

end Clarke
