import Hume.Basic

/-! Section XII: the academical or sceptical philosophy. -/

namespace Hume.H12

/-- An argument: something self-evident to a faculty, or a step a faculty takes
from another argument. -/
inductive Argument (Faculty : Type) where
  | principle (by_ : Faculty)
  | step (by_ : Faculty) (from_ : Argument Faculty)

def Argument.Trusted {F : Type} (trusted : F → Prop) : Argument F → Prop
  | .principle f => trusted f
  | .step f a => trusted f ∧ a.Trusted trusted

/-- §12 ¶116. Doubt every faculty and no argument can restore one. -/
theorem a1 {F : Type} (trusted : F → Prop) (doubt : ∀ f, ¬ trusted f) (a : Argument F) :
    ¬ a.Trusted trusted := by
  cases a with
  | principle f => exact doubt f
  | step f a => exact fun h => doubt f h.1

/-- §12 ¶117-119. The same perceptions, with objects behind them or without: no
way of reading the perceptions is right in both. -/
theorem a2 {Perceptions : Type} (infer : Perceptions → Bool) (p : Perceptions) :
    ∃ world : Bool, infer p ≠ world :=
  ⟨!infer p, by cases infer p <;> decide⟩

/-- §12 ¶120. "If his veracity were at all concerned, our senses would be
entirely infallible." Only if a truthful maker answers for every appearance. -/
theorem a3 {A : Type} (false_ authored : A → Prop) (truthful : ∀ a, authored a → ¬ false_ a)
    (all : ∀ a, authored a) : ∀ a, ¬ false_ a :=
  fun a => truthful a (all a)

/-- A maker can author no falsehood while other causes produce some. -/
theorem a3_needs_every_appearance :
    ∃ false_ authored : Bool → Prop, (∀ a, authored a → ¬ false_ a) ∧ ∃ a, false_ a :=
  ⟨fun a => a = true, fun a => a = false, fun _ h h' => by simp [h] at h', true, rfl⟩

/-- §12 ¶122. Extension cannot be conceived without colour, colour is only in the
mind, so extension is. The last step needs what cannot be conceived apart to be
unable to exist apart. -/
theorem a4 {Q : Type} (conceivedOnlyWith existsOnlyWith : Q → Q → Prop) (inMind : Q → Prop)
    (conceptionBinds : ∀ x y, conceivedOnlyWith x y → existsOnlyWith x y)
    (follows : ∀ x y, existsOnlyWith x y → inMind y → inMind x)
    (extension colour : Q) (h : conceivedOnlyWith extension colour) (c : inMind colour) :
    inMind extension :=
  follows _ _ (conceptionBinds _ _ h) c

theorem a4_needs_binding :
    ∃ conceivedOnlyWith existsOnlyWith : Bool → Bool → Prop,
      conceivedOnlyWith true false ∧ ¬ existsOnlyWith true false :=
  ⟨fun _ _ => True, fun _ _ => False, trivial, id⟩

/-! #### §12 ¶124-125: infinite divisibility

Halve a length again and again: the `n`th part is one of `2^n`. -/

/-- There is always a smaller part, and yet no part smaller than all of these:
divisibility without end needs no infinitely small quantity. -/
theorem a5_refutes_infinitesimal :
    (∀ n : Nat, 2 ^ n < 2 ^ (n + 1)) ∧ ¬ ∃ m, ∀ n, 2 ^ n < 2 ^ m := by
  refine ⟨fun n => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n), fun ⟨m, h⟩ => ?_⟩
  exact Nat.lt_irrefl _ (h m)

/-- The same for time: `n` halves of what remains, `2^n - 1` parts in `2^n`,
never exceed the whole. -/
theorem a5_time (n : Nat) : 2 ^ n - 1 < 2 ^ n := by
  have := Nat.two_pow_pos n
  omega

/-- ¶124's own example, the angle of contact between a circle and its tangent.
Order angles by their size in straight lines first, and by how the curve bends
second. -/
def Below (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Every angle of contact is more than nothing and less than every angle between
straight lines, and there is no end of smaller ones. It is strange and it is not
contradictory: no angle is below itself. -/
theorem a5_refutes_contradiction :
    (∀ c, 0 < c → Below (0, 0) (0, c) ∧ ∀ straight, 0 < straight → Below (0, c) (straight, 0)) ∧
    (∀ c, Below (0, c) (0, c + 1)) ∧ ∀ a, ¬ Below a a := by
  refine ⟨fun c hc => ⟨Or.inr ⟨rfl, hc⟩, fun _ hs => Or.inl hs⟩,
    fun c => Or.inr ⟨rfl, Nat.lt_succ_self c⟩, fun a h => ?_⟩
  rcases h with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h

/-- §12 ¶128. If nothing is done without belief, a doubt that removed all belief
would end all action. -/
theorem a6 {Person : Type} (acts believes : Person → Prop) (needs : ∀ p, acts p → believes p)
    (p : Person) (pyrrhonist : ¬ believes p) : ¬ acts p :=
  fun h => pyrrhonist (needs p h)

/-- A sceptic may hold that one acts on appearances without believing. -/
theorem a6_needs_belief : ∃ acts believes : Unit → Prop, acts () ∧ ¬ believes () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- §12 ¶130. If settling the origin of worlds needs at least what settling that
a stone falls needs, and we lack the second, we lack the first. -/
theorem a7 (stone worlds : Prop) (harder : worlds → stone) (cannot : ¬ stone) : ¬ worlds :=
  fun h => cannot (harder h)

theorem a7_needs_ordering : ∃ stone worlds : Prop, worlds ∧ ¬ stone :=
  ⟨False, True, trivial, id⟩

/-- §12 ¶131. A demonstration that is not about quantity or number. -/
theorem a8_refutes_only_quantity {T : Type} (red round coloured : T → Prop)
    (all : ∀ x, red x → coloured x) (some_ : ∃ x, red x ∧ round x) :
    ∃ x, round x ∧ coloured x :=
  let ⟨x, hr, ho⟩ := some_
  ⟨x, ho, all x hr⟩

/-- §12 ¶132. If there is a conceivable world with nothing in it, no existence
holds in every conceivable world. -/
theorem a9 {World Thing : Type} (exists_ : World → Thing → Prop) (empty : World)
    (nothing : ∀ x, ¬ exists_ empty x) : ¬ ∀ w, ∃ x, exists_ w x :=
  fun h => let ⟨x, hx⟩ := h empty; nothing x hx

/-- If something, a number say, exists in every conceivable world, then some
existence can be demonstrated. -/
theorem a9_needs_empty_world :
    ∃ exists_ : Bool → Nat → Prop, ∀ w, ∃ x, exists_ w x :=
  ⟨fun _ _ => True, fun _ => ⟨0, trivial⟩⟩

/-- §12 ¶132. Keep what reasons about quantity or about matters of fact; burn the
rest. A volume holding only this rule does neither. -/
theorem a10 {V : Type} (abstract experimental keep : V → Prop)
    (rule : ∀ v, keep v → abstract v ∨ experimental v) (rulebook : V)
    (notAbstract : ¬ abstract rulebook) (notExperimental : ¬ experimental rulebook) :
    ¬ keep rulebook :=
  fun h => (rule _ h).elim notAbstract notExperimental

/-- The same rulebook survives a rule that keeps any demonstrative reasoning,
if demonstration reaches beyond quantity and number: the rule then does not
condemn itself. -/
theorem a10_needs_narrow_abstract :
    ∃ abstract experimental demonstrative keep : Unit → Prop,
      ¬ abstract () ∧ ¬ experimental () ∧ keep () ∧
      ∀ v, keep v → demonstrative v ∨ experimental v :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => True, id, id, trivial,
    fun _ _ => Or.inl trivial⟩

end Hume.H12
