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

/-- Where an appearance comes from. -/
inductive Source | maker | fever
  deriving DecidableEq

/-- A maker can author no falsehood while other causes produce some: what a
fever produces is false, and what the maker authors is not. -/
theorem a3_needs_every_appearance :
    let false_ : Source → Prop := fun s => s = .fever
    let authored : Source → Prop := fun s => s = .maker
    (∀ a, authored a → ¬ false_ a) ∧ ∃ a, false_ a :=
  ⟨fun _ h h' => by simp_all, .fever, rfl⟩

/-- §12 ¶122. Extension cannot be conceived without colour, colour is only in the
mind, so extension is. The last step needs what cannot be conceived apart to be
unable to exist apart. -/
theorem a4 {Q : Type} (conceivedOnlyWith existsOnlyWith : Q → Q → Prop) (inMind : Q → Prop)
    (conceptionBinds : ∀ x y, conceivedOnlyWith x y → existsOnlyWith x y)
    (follows : ∀ x y, existsOnlyWith x y → inMind y → inMind x)
    (extension colour : Q) (h : conceivedOnlyWith extension colour) (c : inMind colour) :
    inMind extension :=
  follows _ _ (conceptionBinds _ _ h) c

/-- A thing is extended or not, coloured or not. -/
structure Thing where
  extended : Bool
  coloured : Bool

/-- What one who has only sight meets: only things that are coloured. For him,
extension never comes without colour. -/
def sighted : List Thing := [⟨true, true⟩, ⟨false, true⟩]

/-- In what he has met, whatever is extended is coloured, so extension is conceived
only with colour. Yet a thing in the dark is extended and has no colour. What
cannot be conceived apart need not be unable to exist apart. -/
theorem a4_needs_binding :
    (∀ t ∈ sighted, t.extended = true → t.coloured = true) ∧
      ∃ t : Thing, t.extended = true ∧ t.coloured = false :=
  ⟨by decide, ⟨true, false⟩, rfl, rfl⟩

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

/-- ¶124's own example, the angle of contact between a circle and its tangent:
no angle, the angle a circle of diameter `d` makes, or an angle between straight
lines. -/
inductive Angle | nothing | contact (d : Nat) | straight (size : Nat)

/-- A wider circle makes a smaller angle of contact, and every angle of contact is
smaller than every angle between straight lines. -/
def Below : Angle → Angle → Prop
  | .nothing, .contact _ => True
  | .nothing, .straight n => 0 < n
  | .contact d, .contact e => e < d
  | .contact _, .straight n => 0 < n
  | .straight m, .straight n => m < n
  | _, _ => False

/-- Every angle of contact is more than nothing and less than every angle between
straight lines, and there is no end of smaller ones. It is strange and it is not
contradictory: this is a strict order. -/
theorem a5_refutes_contradiction :
    (∀ d, Below .nothing (.contact d) ∧ ∀ n, 0 < n → Below (.contact d) (.straight n)) ∧
    (∀ d, Below (.contact (d + 1)) (.contact d)) ∧ (∀ a, ¬ Below a a) ∧
    ∀ a b c, Below a b → Below b c → Below a c := by
  refine ⟨fun d => ⟨trivial, fun _ h => h⟩, fun d => Nat.lt_succ_self d, fun a h => ?_,
    fun a b c hab hbc => ?_⟩
  · cases a <;> simp [Below] at h
  · cases a <;> cases b <;> cases c <;> simp [Below] at hab hbc ⊢ <;> omega

/-- §12 ¶128. If nothing is done without belief, a doubt that removed all belief
would end all action. -/
theorem a6 {Person : Type} (acts believes : Person → Prop) (needs : ∀ p, acts p → believes p)
    (p : Person) (pyrrhonist : ¬ believes p) : ¬ acts p :=
  fun h => pyrrhonist (needs p h)

/-- An agent has a credence in the world behind appearances and a habit of acting. -/
structure Agent where
  credence : Nat
  habit : Nat

def Agent.believes (a : Agent) : Prop := 50 ≤ a.credence
def Agent.acts (a : Agent) : Prop := 1 ≤ a.habit

/-- A sceptic may hold that one acts on appearances without believing: no
credence, a long habit. This is what Hume says of the Pyrrhonist, who is carried
by custom and not by an argument. -/
theorem a6_needs_belief : ∃ a : Agent, a.acts ∧ ¬ a.believes :=
  ⟨⟨0, 100⟩, by simp [Agent.acts], by simp [Agent.believes]⟩

/-- §12 ¶130. If settling the origin of worlds needs at least what settling that
a stone falls needs, and we lack the second, we lack the first. -/
theorem a7 (stone worlds : Prop) (harder : worlds → stone) (cannot : ¬ stone) : ¬ worlds :=
  fun h => cannot (harder h)

/-- What each question needs and what we have. A fall of a stone needs a thousand
observed falls and we have ten; the origin of worlds needs one sign of a maker's
hand and, let us say, we have it. -/
structure Question where
  need : Nat
  have_ : Nat

def Question.settled (q : Question) : Prop := q.need ≤ q.have_

/-- "Harder" is a fact about what each needs. If it goes the other way, a world
can be settled where a stone is not. -/
theorem a7_needs_ordering :
    ∃ stone worlds : Question, worlds.settled ∧ ¬ stone.settled ∧ worlds.need < stone.need :=
  ⟨⟨1000, 10⟩, ⟨1, 1⟩, by simp [Question.settled], by simp [Question.settled], by decide⟩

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
    ∃ exists_ : List Nat → Nat → Prop, ∀ w, ∃ x, exists_ w x :=
  -- a world is what exists besides the numbers, which exist in every world
  ⟨fun w x => x = 0 ∨ x ∈ w, fun _ => ⟨0, Or.inl rfl⟩⟩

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
inductive Kind | quantity | fact | logic
  deriving DecidableEq

theorem a10_needs_narrow_abstract :
    let abstract (v : List Kind) := Kind.quantity ∈ v
    let experimental (v : List Kind) := Kind.fact ∈ v
    let demonstrative (v : List Kind) := Kind.quantity ∈ v ∨ Kind.logic ∈ v
    let rulebook : List Kind := [.logic]
    ¬ abstract rulebook ∧ ¬ experimental rulebook ∧ demonstrative rulebook := by
  decide

end Hume.H12
