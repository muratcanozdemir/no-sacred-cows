import Aquinas.Basic

/-! # The fourth way and participation

Latin: *Summa theologiae* I q.2 a.3 (all five ways), q.3 a.4 and a.5, q.44 a.1,
from corpusthomisticum.org.

The fourth way says "quod autem dicitur maxime tale in aliquo genere, est causa
omnium quae sunt illius generis, sicut ignis, qui est maxime calidus, est causa
omnium calidorum" and "quae sunt maxime vera, sunt maxime entia". I q.44 a.1 gives
the ground: "si aliquid invenitur in aliquo per participationem, necesse est quod
causetur in ipso ab eo cui essentialiter convenit; sicut ferrum fit ignitum ab
igne", and that "esse subsistens non potest esse nisi unum, sicut si albedo esset
subsistens, non posset esse nisi una, cum albedines multiplicentur secundum
recipientia". -/

namespace Aquinas
variable {α : Type}

section Participation
variable (Has Ess : α → Prop) (cause : α → α → Prop)

/-- Has it without being it. -/
def Participates (x : α) : Prop := Has x ∧ ¬ Ess x

/-- I q.44 a.1: what has it by participation is caused by what has it
essentially. -/
def ParticipationPrinciple : Prop :=
  ∀ x, Participates Has Ess x → ∃ y, Ess y ∧ cause y x

theorem participation_gives_bearer (p : ParticipationPrinciple Has Ess cause) {x : α}
    (h : Participates Has Ess x) : ∃ y, Ess y :=
  let ⟨y, hy, _⟩ := p x h; ⟨y, hy⟩

/-- The principle carries more than "participants have causes": here everything
has it by participation and has a cause, and nothing has it essentially. Iron is
heated by iron, without end. -/
theorem caused_without_bearer :
    ∃ (Has Ess : Nat → Prop) (cause : Nat → Nat → Prop),
      (∀ x, Participates Has Ess x → ∃ y, cause y x) ∧
      (∃ x, Participates Has Ess x) ∧ ¬ ∃ y, Ess y :=
  ⟨fun _ => True, fun _ => False, fun y x => y = x + 1,
    fun x _ => ⟨x + 1, rfl⟩, ⟨0, trivial, fun h => h⟩, fun ⟨_, h⟩ => h⟩

/-- A bearer comes from the second way's premise: if every participant is derived
from something uncaused, and the uncaused has it essentially, there is one. -/
theorem bearer_from_derivation (Ess : α → Prop) (c : α → α → Prop)
    (derived : ∀ x, Derived c x) (essential : ∀ y, First c y → Ess y) (a : α) :
    ∃ y, Ess y :=
  let ⟨y, hy⟩ := arrive_at_first c a (derived a); ⟨y, essential y hy⟩

end Participation

/-! ### One subsisting being -/

section One
variable (Receives : α → α → Prop)

/-- Nothing receives it: "esse subsistens". -/
def Subsisting (x : α) : Prop := ∀ r, ¬ Receives r x

/-- "Albedines multiplicentur secundum recipientia": two instances differ only
by what receives them. -/
def MultipliedByReceivers : Prop :=
  ∀ x y : α, x ≠ y → (∃ r, Receives r x) ∨ (∃ r, Receives r y)

theorem subsisting_unique (m : MultipliedByReceivers Receives) {x y : α}
    (hx : Subsisting Receives x) (hy : Subsisting Receives y) : x = y :=
  Classical.byContradiction fun ne =>
    (m x y ne).elim (fun ⟨r, h⟩ => hx r h) (fun ⟨r, h⟩ => hy r h)

/-- Without it, two subsisting beings. -/
theorem two_subsisting :
    ∃ Receives : Bool → Bool → Prop,
      Subsisting Receives true ∧ Subsisting Receives false ∧ true ≠ false :=
  ⟨fun _ _ => False, fun _ h => h, fun _ h => h, by decide⟩

end One

/-! ### The three maxima

"Quae sunt maxime vera, sunt maxime entia" (Metaphysics II, cited in the fourth
way): the maximum of truth and of being are one. -/

section Maxima
variable (MaxTrue MaxBeing MaxGood : α → Prop)

def Identified (P Q : α → Prop) : Prop := ∀ x, P x → Q x

/-- Having a maximum of each says nothing of whether they are one. -/
theorem maxima_not_identified :
    ∃ MaxTrue MaxBeing : Bool → Prop,
      (∃ x, MaxTrue x) ∧ (∃ x, MaxBeing x) ∧ ¬ Identified MaxTrue MaxBeing :=
  ⟨fun x => x = true, fun x => x = false, ⟨true, rfl⟩, ⟨false, rfl⟩,
    fun h => by have := h true rfl; cases this⟩

/-- With the identifications, one thing is maximum of all three. -/
theorem one_maximum (a : Identified MaxTrue MaxBeing) (b : Identified MaxBeing MaxGood)
    {x : α} (h : MaxTrue x) : MaxBeing x ∧ MaxGood x :=
  ⟨a x h, b x (a x h)⟩

end Maxima

end Aquinas
