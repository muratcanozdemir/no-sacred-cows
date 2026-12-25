import Descartes.Basic

/-! The fifth Meditation: true and immutable natures, the second proof of God,
and what certainty depends on. -/

namespace Descartes.D5

/-- ¶89-90. What follows from a nature is not chosen by the one who thinks it:
once every figure of that nature has a property, none of them lacks it, whatever
I wish. -/
theorem a1 {Figure : Type} (nature property : Figure → Prop)
    (demonstrated : ∀ f, nature f → property f) : ¬ ∃ f, nature f ∧ ¬ property f :=
  fun ⟨f, n, lacks⟩ => lacks (demonstrated f n)

/-- A rule I make up: a piece starts at square 0 and moves two squares at a time. -/
inductive Reaches : Nat → Prop
  | start : Reaches 0
  | move {n} : Reaches n → Reaches (n + 2)

/-- What I had in mind in making it: the first few squares. -/
def ThoughtOf (n : Nat) : Prop := n ≤ 4

theorem reaches_even {n : Nat} (h : Reaches n) : n % 2 = 0 := by
  induction h with
  | start => rfl
  | move _ ih => omega

theorem reaches_double : ∀ k, Reaches (2 * k)
  | 0 => .start
  | k + 1 => .move (reaches_double k)

/-- That I discover in a thing what I did not put there does not show I did not
make it. My rule never lands on an odd square and does reach the hundredth, neither
of which I had in mind in making it. -/
theorem a1_refutes_discovery :
    (∀ n, Reaches n → n % 2 = 0) ∧ Reaches 100 ∧ ¬ ThoughtOf 100 :=
  ⟨fun _ => reaches_even, reaches_double 50, by unfold ThoughtOf; omega⟩

/-- ¶91. The supreme being has every perfection, and existence is one; so what is
a supreme being exists. -/
theorem a2 {Being P : Type} (supreme : Being → Prop) (perfection : P → Prop) (has : Being → P → Prop)
    (all : ∀ b, supreme b → ∀ p, perfection p → has b p) (existence : P) (one : perfection existence)
    (god : Being) (is : supreme god) : has god existence :=
  all _ is _ one

/-- The rule is met where there is no such thing: "every supreme being exists" is
true of a world in which nothing is supreme. -/
theorem a2_refutes_existence :
    ∃ (supreme exists_ : Unit → Prop), (∀ b, supreme b → exists_ b) ∧ ¬ ∃ b, supreme b :=
  ⟨fun _ => False, fun _ => True, fun _ _ => trivial, fun ⟨_, h⟩ => h⟩

/-- ¶93-94. That existence cannot be separated from God says that no god lacks
it. -/
theorem a3 {Being : Type} (god exists_ : Being → Prop) (inseparable : ∀ b, god b → exists_ b) :
    ¬ ∃ b, god b ∧ ¬ exists_ b :=
  fun ⟨b, g, n⟩ => n (inseparable b g)

/-- "Because I cannot conceive God unless as existing, he really exists" does not
follow: as with mountain and valley, the two may be inseparable and neither be. -/
theorem a3_refutes_really :
    ∃ (god exists_ : Unit → Prop), (∀ b, god b → exists_ b) ∧ ¬ ∃ b, god b ∧ exists_ b :=
  ⟨fun _ => False, fun _ => True, fun _ h => h.elim, fun ⟨_, h, _⟩ => h⟩

/-- ¶95. An idea I did not make presents a true and immutable nature; such a
nature, when it includes necessary existence, is had by something. -/
theorem a4 {Nature : Type} (madeByMe immutable includesExistence had : Nature → Prop)
    (native : ∀ n, ¬ madeByMe n → immutable n)
    (instanced : ∀ n, immutable n → includesExistence n → had n) (god : Nature)
    (notMine : ¬ madeByMe god) (includes : includesExistence god) : had god :=
  instanced _ (native _ notMine) includes

/-- The restriction to some natures cannot be dropped. If whatever nature
includes existence were had, there would be an existing thing that does not
exist, or that is both round and square: anything at all. -/
theorem a4_needs_restriction {Being : Type} (exists_ : Being → Prop) :
    ¬ ∀ nature : Being → Prop, ∃ b, nature b ∧ exists_ b :=
  fun h => (h fun _ => False).elim fun _ ⟨no, _⟩ => no

/-- ¶95. If it is a perfection of each supreme being to have no equal, there are
not two. -/
theorem a5 {Being : Type} (supreme : Being → Prop)
    (unrivalled : ∀ a, supreme a → ∀ b, supreme b → b = a) (a b : Being)
    (ha : supreme a) (hb : supreme b) : b = a :=
  unrivalled a ha b hb

/-- Perfections that each can have alone do not exclude a second who has them
all. -/
theorem a5_needs_exclusion :
    ∃ supreme : Bool → Prop, supreme true ∧ supreme false ∧ true ≠ false :=
  ⟨fun _ => True, trivial, trivial, fun h => Bool.noConfusion h⟩

/-- ¶97-99. Without God I may doubt what I remember having proved; with him, and
with a memory that does not invent proofs, what I remember is true. -/
theorem a6 {P : Type} (remembered perceived true_ : P → Prop)
    (memory : ∀ p, remembered p → perceived p) (rule : ∀ p, perceived p → true_ p) :
    ∀ p, remembered p → true_ p :=
  fun p h => rule p (memory p h)

/-- The rule of truth covers what was clearly perceived, not what I remember as
having been. -/
theorem a6_needs_memory :
    ∃ remembered perceived true_ : Unit → Prop,
      (∀ p, perceived p → true_ p) ∧ remembered () ∧ ¬ true_ () :=
  ⟨fun _ => True, fun _ => False, fun _ => False, fun _ h => h, trivial, id⟩

/-- ¶100. If perfect knowledge admits no ground of doubt, and one who does not
know God has one for everything but what God's existence is known by, such a one
has no perfect knowledge of it. -/
theorem a7 {P : Type} (perfect doubtable : P → Prop) (indubitable : ∀ p, perfect p → ¬ doubtable p)
    (atheist : ∀ p, doubtable p) : ∀ p, ¬ perfect p :=
  fun p h => indubitable p h (atheist p)

/-- First Replies, to Caterus: God can be conceived as possible; a being of such
power, if it can exist at all, can exist by its own power; and what can exist by
its own power always exists. -/
theorem a3_by_power {World : Type} (existsAt : World → Prop) (possible : ∃ w, existsAt w)
    (ownPower : (∃ w, existsAt w) → ∀ w, existsAt w) (here : World) : existsAt here :=
  ownPower possible here

/-- Without the possibility, the principle about power holds and nothing exists. -/
theorem a3_by_power_needs_possible :
    ∃ existsAt : Bool → Prop, ((∃ w, existsAt w) → ∀ w, existsAt w) ∧ ∀ w, ¬ existsAt w :=
  ⟨fun _ => False, fun h => h.elim fun _ no => no.elim, fun _ no => no⟩

end Descartes.D5
