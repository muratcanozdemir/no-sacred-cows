import Godel.Basic

/-! # Gödel on Hartshorne, and the "bad way"

Sources: Kanckos and Lethen, "Kurt Gödel's reception of Charles Hartshorne's
ontological proof" (arXiv 2111.12562; read in full), which transcribes from Gabelsberger
shorthand two pages of notes from Gödel's *Nachlass* (Kurt Gödel Papers, Box 10b, Folder
49) and a note from *MaxPhil* XIV p. 107 (Collected Works III, Appendix B):

"Wenn man annimmt φ(x) ⊃ Nφ(x) [weil aus dem Wesen von x folgend], dann ist es leicht
beweisbar, dass es für jedes kompatible System von Eigenschaften ein Ding gibt, aber das
ist der schlechte Weg. Vielmehr soll φ(x) ⊃ Nφ(x) erst aus der Existenz Gottes folgen."
(Tr. Collected Works III: "If φ(x) ⊃ Nφ(x) is assumed [as following from the essence of
x], then it is easily provable that for every compatible system of properties there is a
thing, but that is the inferior way. Rather φ(x) ⊃ Nφ(x) should follow first from the
existence of God.")

The Latin of Anselm and Hartshorne's formalisation, as the paper presents them: II is
N(Mq ⊃ q), III is N(q ⊃ Nq). -/

namespace Godel

section Hartshorne
variable {W : Type} (R : W → W → Prop)

/-- Hartshorne's "perfection could not exist contingently", Proslogion III, as holding at
every world: whatever is so is necessarily so. -/
def Anselm3 (q : W → Prop) : Prop := ∀ w, q w → ∀ v, R w v → q v

/-- Proslogion II as holding at every world: if it is possible, it is. -/
def Anselm2 (q : W → Prop) : Prop := ∀ w, (∃ v, R w v ∧ q v) → q w

/-- The proof of q from its possibility and III, in a symmetric frame (KB), with no
reflexivity, transitivity or euclideanness. -/
theorem hartshorne_kb (symm : Symmetric R) (q : W → Prop) (iii : Anselm3 R q) (w : W)
    (possible : ∃ v, R w v ∧ q v) : q w := by
  obtain ⟨v, hv, qv⟩ := possible
  exact iii v qv w (symm w v hv)

/-- Anselm's two ways, as Gödel's notes put them, say the same in KB (Sobel's
equivalence, Kanckos and Lethen section 4). -/
theorem anselm_two_ways_equivalent (symm : Symmetric R) (q : W → Prop) :
    Anselm2 R q ↔ Anselm3 R q :=
  ⟨fun ii w qw v hv => ii v ⟨w, symm w v hv, qw⟩,
   fun iii w ⟨v, hv, qv⟩ => iii v qv w (symm w v hv)⟩

/-- Without symmetry, III does not give the proof from possibility. -/
theorem hartshorne_needs_symmetry :
    ∃ (R : Bool → Bool → Prop) (q : Bool → Prop), Anselm3 R q ∧ (∃ v, R false v ∧ q v) ∧
      ¬ q false :=
  ⟨fun w v => w = false ∨ v = true, fun w => w = true,
    fun w qw v hv => by cases w <;> cases v <;> simp_all, ⟨true, Or.inl rfl, rfl⟩,
    fun h => Bool.noConfusion h⟩

end Hartshorne

section Lifted
variable {W α : Type} (R : W → W → Prop) (P : W → Property W α → Prop)

/-- Gödel's "type-lifting" of II to properties: what is possibly positive is positive. -/
def A4b' : Prop := ∀ w φ, (∃ v, R w v ∧ P v φ) → P w φ

/-- The type-lifted III is A4; the type-lifted II is its other form. Given A1 and a
symmetric frame they are equivalent: A4 and "possibly positive means positive" are one
premise (Kanckos and Lethen, section 6). -/
theorem a4_iff_possibly_positive (symm : Symmetric R) (a1 : A1 P) :
    A4 R P ↔ A4b' R P :=
  ⟨fun a4 w φ ⟨v, hv, pv⟩ => a4 v φ pv w (symm w v hv),
   fun h w φ pw v hv => by
     refine Classical.byContradiction fun npv => ?_
     have : P v (neg φ) := (a1 v φ).2 npv
     have : P w (neg φ) := h w (neg φ) ⟨v, hv, this⟩
     exact (a1 w φ).1 this pw⟩

end Lifted

section BadWay
variable {W α : Type} (R : W → W → Prop)

/-- "φ(x) ⊃ Nφ(x)": what is so of a thing is so of it necessarily. -/
def Rigid (φ : Property W α) : Prop := ∀ x w, φ x w → ∀ v, R w v → φ x v

/-- Rigid for one property: if it is possibly instanced it is instanced (KB). -/
theorem rigid_possible_instance (symm : Symmetric R) (φ : Property W α) (r : Rigid R φ)
    (w : W) (h : ∃ v, R w v ∧ ∃ x, φ x v) : ∃ x, φ x w := by
  obtain ⟨v, hv, x, hx⟩ := h
  exact ⟨x, r x v hx w (symm w v hv)⟩

/-- Rigid for every property: every compatible system of properties has a thing. Of any
possible description, something satisfies it. -/
theorem rigid_everything_overgenerates (symm : Symmetric R)
    (r : ∀ φ : Property W α, Rigid R φ) (w : W) (φ : Property W α)
    (h : ∃ v, R w v ∧ ∃ x, φ x v) : ∃ x, φ x w :=
  rigid_possible_instance R symm φ (r φ) w h

/-- That is the modal collapse for existence of what is describable: if there is a
world where no thing is φ, and a world where a thing is, then rigidity fails. A
contingently instanced property is not rigid. -/
theorem rigid_everything_needs_no_contingent_instance :
    ∃ (R : Bool → Bool → Prop) (φ : Property Bool Unit),
      Symmetric R ∧ (∃ x, φ x true) ∧ ¬ (∃ x, φ x false) ∧ ¬ Rigid R φ :=
  ⟨fun _ _ => True, fun _ w => w = true, fun _ _ _ => trivial, ⟨(), rfl⟩,
    fun ⟨_, h⟩ => Bool.noConfusion h,
    fun r => Bool.noConfusion (r () true rfl false trivial)⟩

end BadWay

end Godel
