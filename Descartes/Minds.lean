import Descartes.Basic

/-! Models for the premises the argument turns on. Each failure here comes from
how the model behaves, not from two predicates chosen to differ. -/

namespace Descartes.Minds

/-! ## One thinker or a relay (¶21, ¶59)

A mind takes something in, says something, and carries a memory forward. One
subject may carry it throughout, or a new one may take it over at every step. -/

/-- What one subject, keeping its memory, says in answer to what it meets. -/
def lasting {In Mem Out : Type} (act : Mem → In → Out × Mem) : Mem → List In → List Out
  | _, [] => []
  | m, i :: is => (act m i).1 :: lasting act (act m i).2 is

/-- The same, where subject `n` hands the memory to subject `n + 1` and ceases.
Each output comes with the number of who gave it. -/
def relay {In Mem Out : Type} (act : Mem → In → Out × Mem) : Nat → Mem → List In → List (Nat × Out)
  | _, _, [] => []
  | n, m, i :: is => (n, (act m i).1) :: relay act (n + 1) (act m i).2 is

/-- Whatever is met, the relay says exactly what the one subject says. So nothing
a mind can say or remember tells which it is. -/
theorem relay_says_the_same {In Mem Out : Type} (act : Mem → In → Out × Mem) (is : List In) :
    ∀ n m, (relay act n m is).map Prod.snd = lasting act m is := by
  induction is with
  | nil => intros; rfl
  | cons i is ih => intro n m; simp [relay, lasting, ih]

/-- And it is a relay of different subjects. -/
theorem relay_changes_hands {In Mem Out : Type} (act : Mem → In → Out × Mem) (m : Mem) (i j : In) :
    (relay act 0 m [i, j]).map Prod.fst = [0, 1] :=
  rfl

/-! ## Awareness of all one's powers (¶60)

Take a power of a thinking thing to be fixed by which of its thoughts it bears
on, and awareness of a power to be a thought whose content it is. -/

/-- Some power is the content of no thought, however thoughts are given their
contents. A mind cannot have, for each thing its thoughts might do, a thought of
it. -/
theorem some_power_unthought {Thought : Type} (content : Thought → Thought → Prop) :
    ∃ power : Thought → Prop, ∀ t, content t ≠ power :=
  ⟨fun t => ¬ content t t, fun t h => by
    have e : content t t = ¬ content t t := congrFun h t
    have no : ¬ content t t := fun c => (e ▸ c) c
    exact no (e ▸ no)⟩

/-! ## Conceiving apart (¶109)

Two ideas, of a mind and of a body, are met with different appearances. What can
be conceived is what some assignment of things to the ideas allows, given only
the appearances. -/

/-- A way the ideas might refer: two ideas that appear alike get one thing. -/
def Allowed {Idea Look Thing : Type} (look : Idea → Look) (ref : Idea → Thing) : Prop :=
  ∀ a b, look a = look b → ref a = ref b

/-- Where the ideas differ in appearance, it can be conceived that they are of
two things and it can be conceived that they are of one. So conceiving them
apart goes the same way whichever is so. -/
theorem conceivable_both_ways {Look : Type} (look : Bool → Look) (differ : look true ≠ look false) :
    (∃ ref : Bool → Bool, Allowed look ref ∧ ref true ≠ ref false) ∧
      ∃ ref : Bool → Bool, Allowed look ref ∧ ref true = ref false := by
  refine ⟨⟨id, fun a b h => ?_, by decide⟩, ⟨fun _ => true, fun _ _ _ => rfl, rfl⟩⟩
  cases a <;> cases b
  · rfl
  · exact absurd h.symm differ
  · exact absurd h differ
  · rfl

/-! ## More in the effect than in the causes (¶42)

Count what a thing can be by the number of its states. -/

/-- Two causes acting together can be in every pairing of their states: more
than the two have between them. -/
theorem jointly_more (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) : a + b < a * b := by
  have h₁ : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha
  have h₂ : a * 3 ≤ a * b := Nat.mul_le_mul_left a hb
  omega

/-! ## Perfections that cannot be had together (¶91-95)

Three perfections of choice, of which a being can take any two. -/

/-- Each two can be had together and no being has all three. So that no two of
the divine perfections exclude one another does not show that one being can have
them all. -/
theorem pairwise_not_jointly :
    ∃ has : Fin 3 → Fin 3 → Prop,
      (∀ p q, ∃ b, has b p ∧ has b q) ∧ ¬ ∃ b, ∀ p, has b p :=
  ⟨fun b p => p ≠ b, by decide, by decide⟩

/-! ## Coherence and dreams (¶124)

The waking world and a dreamer are each something that yields one experience
after another. -/

def stream {State E : Type} (next : State → State) (shows : State → E) (start : State) :
    Nat → E
  | 0 => shows start
  | n + 1 => stream next shows (next start) n

/-- For any waking life there is a dreamer, with no world outside, who has the
same experiences for ever. So it passes every test of how experiences hang
together that the waking life passes. -/
theorem dream_passes {World E : Type} (next : World → World) (shows : World → E) (w : World)
    (coherent : (Nat → E) → Prop) (h : coherent (stream next shows w)) :
    ∃ (State : Type) (step : State → State) (seen : State → E) (s : State),
      coherent (stream step seen s) := by
  have copy : ∀ f : Nat → E, stream (fun g : Nat → E => fun n => g (n + 1)) (fun g => g 0) f = f := by
    intro f; funext n
    induction n generalizing f with
    | zero => rfl
    | succ n ih => exact ih _
  exact ⟨Nat → E, fun g n => g (n + 1), fun g => g 0, stream next shows w, by rw [copy]; exact h⟩

end Descartes.Minds
