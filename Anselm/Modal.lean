import Anselm.Basic

/-! # The Reply's modal argument, and the criterion of Reply IV

Latin: Anselm, *Responsio contra Gaunilonem*, chapters I and IV (Migne text, read
in full). Translation for the quotations: S. N. Deane (1903).

I: "quidquid cogitari potest et non est; si esset, posset vel actu vel intellectu
non esse" ("whatever can be conceived and does not exist, if it existed, could
fail to be, in fact or in thought"). So if the unsurpassed can be conceived to
exist and does not, it would, if it existed, be able not to exist, and then it
would not be unsurpassed.

IV: "illa quippe omnia et sola possunt cogitari non esse, quae initium, aut finem,
aut partium habent coniunctionem" ("all those and only those can be conceived not
to be which have a beginning, an end, or a composition of parts"). -/

namespace Anselm

section Modal
variable {W α : Type} (R : W → W → Prop) (E U : α → W → Prop)

/-- III's premise in a frame: whatever exists at `v` and is unsurpassed there
exists at every world open from `v`. Anselm: "nec actu nec intellectu posset non
esse". -/
def NecessaryIfAny : Prop := ∀ x v, U x v → E x v → ∀ u, R v u → E x u

/-- It can be conceived to exist: at some open world something is unsurpassed
and exists. -/
def Possibly (w : W) : Prop := ∃ v, R w v ∧ ∃ x, U x v ∧ E x v

/-- The Reply's step "if it existed, it could fail to be" is the step from `w` to
a world `v` and back: the frame must be symmetric. -/
theorem modal_reply (symm : ∀ w v, R w v → R v w) (n : NecessaryIfAny R E U)
    (w : W) (p : Possibly R E U w) : ∃ x, E x w := by
  obtain ⟨v, hv, x, hx, ex⟩ := p
  exact ⟨x, n x v hx ex w (symm w v hv)⟩

/-- Without symmetry the same premises leave it unreal: a frame that is reflexive
and transitive, where the world that has it does not see back. -/
theorem modal_reply_needs_symmetry :
    ∃ (R : Bool → Bool → Prop) (E U : Unit → Bool → Prop),
      (∀ w, R w w) ∧ (∀ a b c, R a b → R b c → R a c) ∧
      NecessaryIfAny R E U ∧ Possibly R E U false ∧ ¬ ∃ x, E x false := by
  refine ⟨fun w v => w = false ∨ v = true, fun _ w => w = true, fun _ w => w = true,
    fun w => by cases w <;> simp, ?_, ?_, ⟨true, Or.inl rfl, (), rfl, rfl⟩, ?_⟩
  · intro a b c h1 h2
    cases a <;> cases c <;> simp_all
  · intro x v _ ex u hu
    subst ex
    cases u <;> simp_all
  · rintro ⟨_, h⟩
    exact Bool.noConfusion h

/-- Without the premise that the unsurpassed could not fail to be, symmetry is
not enough. -/
theorem modal_reply_needs_necessity :
    ∃ (R : Bool → Bool → Prop) (E U : Unit → Bool → Prop),
      (∀ w v, R w v → R v w) ∧ Possibly R E U false ∧ ¬ ∃ x, E x false := by
  refine ⟨fun _ _ => True, fun _ w => w = true, fun _ w => w = true,
    fun _ _ _ => trivial, ⟨true, trivial, (), rfl, rfl⟩, ?_⟩
  rintro ⟨_, h⟩
  exact Bool.noConfusion h

/-- The same premises can be run backward. If the unsurpassed stays unsurpassed
where it exists, and the frame is an equivalence, then one open world with nothing
unsurpassed and real excludes every such thing from every open world. "It can be
conceived not to exist" is as good a premise as "it can be conceived to exist". -/
theorem reverse_reply (symm : ∀ w v, R w v → R v w)
    (trans : ∀ a b c, R a b → R b c → R a c) (n : NecessaryIfAny R E U)
    (stays : ∀ x u v, U x u → E x v → U x v) (w : W)
    (o : ∃ v, R w v ∧ ∀ x, ¬ (U x v ∧ E x v)) :
    ∀ u, R w u → ∀ x, ¬ (U x u ∧ E x u) := by
  obtain ⟨v, hv, none⟩ := o
  rintro u hu x ⟨ux, ex⟩
  have ev : E x v := n x u ux ex v (trans u w v (symm w u hu) hv)
  exact none x ⟨stays x u v ux ev, ev⟩

/-- III's reason for it, in the frame: if something exists at `v` and fails at an
open world, something exists necessarily, and that is greater. Then no such thing
is unsurpassed, and the premise above follows. -/
theorem necessary_if_any_of_third (Gr : α → α → W → Prop)
    (third : ∀ x v, E x v → (∃ u, R v u ∧ ¬ E x u) → ∃ y, Gr y x v)
    (top : ∀ x v, U x v → ∀ y, ¬ Gr y x v) : NecessaryIfAny R E U := by
  intro x v hx ex u hu
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨y, hy⟩ := third x v ex ⟨u, hu, ne⟩
  exact top x v hx y hy

end Modal

/-! ### The criterion of IV

`Plain x`: no beginning, no end, no parts. `Thinkable x`: `x` can be conceived not
to be, in the first sense of IV (as one can conceive what one knows to exist, "non
existimando, sed fingendo"). -/

section Criterion
variable {α : Type} (Plain Thinkable Necessary : α → Prop)

/-- "Illa omnia et sola": the second half, that what is plain cannot be so
conceived. -/
def OnlyTheComposite : Prop := ∀ x, Plain x → ¬ Thinkable x

/-- What can be conceived not to be is what does not exist necessarily. -/
def ThinkableIsContingent : Prop := ∀ x, Thinkable x ↔ ¬ Necessary x

/-- Read so, the second half says that whatever has no beginning, end or parts
exists necessarily. -/
theorem sola_is_necessity (c : ThinkableIsContingent Thinkable Necessary) :
    OnlyTheComposite Plain Thinkable ↔ ∀ x, Plain x → Necessary x :=
  ⟨fun h x p => Classical.byContradiction fun nn => h x p ((c x).2 nn),
   fun h x p t => ((c x).1 t) (h x p)⟩

/-- A thing may have no beginning, end or parts and still be conceivable as not
existing: a number, for one who takes it to be a fiction; or an everlasting simple
thing that is just there. -/
theorem sola_needs_necessity :
    ∃ (Plain Thinkable Necessary : Unit → Prop),
      ThinkableIsContingent Thinkable Necessary ∧ ∃ x, Plain x ∧ Thinkable x :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => ⟨fun _ h => h, fun _ => trivial⟩,
    (), trivial, trivial⟩

end Criterion

end Anselm
