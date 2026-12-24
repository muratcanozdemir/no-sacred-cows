import Clarke.Basic

/-! # Absolute necessity is uniform: eternity, motion, number (Propositions V, VII, VIII)

*A Demonstration of the Being and Attributes of God* (1705), read in the
early nineteenth-century reprint (the OCR of the archive.org scan, corrected by
hand where it is garbled).

Prop. V: "this necessity being absolute, and not depending upon any thing
external, must be always unalterably the same; nothing being alterable but what
is capable of being affected by somewhat without itself."

Prop. VII: "necessity absolute, in itself, is simple and uniform and universal,
without any possible difference ... Absolute necessity, in which there can be no
variation in any kind or degree, cannot be the ground of existence of a number of
beings, however similar and agreeing: because, without any other difference, even
number is itself a manifest deformity or inequality ... of efficiency".

Prop. VIII, fourth argument: if motion were self-existent, "the determination of
this self-existent motion must be every way at once, the effect of it could be
nothing else but a perpetual rest".

Fourth Reply to Leibniz (1716): two drops of water exactly alike are still two.
That reply is why the first argument for unity fails in Clarke's own hands. -/

namespace Clarke

/-! ### Indifference: all or none

The one move behind Props. V, VI and VII: a ground that does not mention an index
(a time, a place, an individual) yields existence at every index or at none. -/

/-- A ground indifferent to the index holds at all of them if at one. -/
theorem indifferent_ground_all_or_none {I : Type} (g : I → Prop)
    (u : ∀ i j, g i ↔ g j) {i : I} (h : g i) (j : I) : g j := (u i j).mp h

/-- Read over individuals, indifference gives all or none, never one: two
individuals may both be necessary under an indifferent ground. So the first argument
for unity is not an argument from indifference among individuals; Clarke needs
"alike in kind" ("the one simple essence") together with the identity of things
alike in kind. -/
theorem indifference_over_individuals_is_not_unity :
    ∃ N : Bool → Prop, (∀ i j, N i ↔ N j) ∧ N true ∧ N false :=
  ⟨fun _ => True, fun _ _ => Iff.rfl, trivial, trivial⟩

/-! ### V. Eternity -/

section Eternity
variable {α T : Type} (ex : α → T → Prop) (Acts : α → α → T → Prop)

/-- Nothing acts on `x` from outside. -/
def Unaffected (x : α) : Prop := ∀ y t, y ≠ x → ¬ Acts y x t

/-- "Nothing is alterable but what is capable of being affected by somewhat
without itself": whether `x` exists differs between two times only if something
other than `x` acted on it. -/
def AlterationFromOutside : Prop :=
  ∀ x t t', ¬ (ex x t ↔ ex x t') → ∃ y s, y ≠ x ∧ Acts y x s

/-- Prop. V: what is unaffected exists at every time if it exists at one. -/
theorem eternal_of_unaffected (a : AlterationFromOutside ex Acts) {x : α}
    (u : Unaffected Acts x) {t t' : T} (h : ex x t) : ex x t' :=
  Classical.byContradiction fun n =>
    let ⟨y, s, ne, hs⟩ := a x t t' fun e => n (e.mp h)
    u y s ne hs

/-- The premise is needed. A being may be independent and yet have a lifespan of
its own: it exists for five ticks, and nothing acts on it. Independence, as the
absence of outside causes, does not give "always" unless every alteration
needs an outside cause. -/
theorem eternity_needs_outside_alteration :
    ∃ (ex : Unit → Nat → Prop) (Acts : Unit → Unit → Nat → Prop),
      Unaffected Acts () ∧ ex () 0 ∧ ¬ ex () 5 :=
  ⟨fun _ t => t < 5, fun _ _ _ => False, fun _ _ _ h => h, by decide, by decide⟩

end Eternity

/-! ### VIII. A uniform ground cannot choose a direction -/

/-- `m d` is the motion in direction `d`, with `+1` and `-1` the opposite ways. -/
def NetMotion (m : Bool → Int) : Int := m true - m false

/-- If the necessity of the motion is the same for every direction, the motion
in opposite directions is equal and the resultant is rest (Prop. VIII, fourth
argument). -/
theorem uniform_motion_is_rest (m : Bool → Int) (u : ∀ d d', m d = m d') :
    NetMotion m = 0 := by
  unfold NetMotion; rw [u true false]; omega

/-- A motion with a direction needs a ground that is not uniform. -/
theorem directed_motion_not_uniform :
    ∃ m : Bool → Int, NetMotion m ≠ 0 ∧ ¬ ∀ d d', m d = m d' :=
  ⟨fun d => if d then 1 else 0, by decide, fun h => by have := h true false; simp at this⟩

/-! ### VII. Number

`Alike x y`: no difference of quality. `N`: exists necessarily. -/

section Number
variable {α : Type} (Alike : α → α → Prop) (N : α → Prop)

/-- "In absolute necessity there can be no difference or diversity of existence":
any two necessary beings are alike. -/
def NecessaryBeingsAlike : Prop := ∀ x y, N x → N y → Alike x y

/-- Leibniz's principle: things alike in every quality are one. -/
def IdentityOfIndiscernibles : Prop := ∀ x y, Alike x y → x = y

/-- The first argument for unity, as it stands, with Leibniz's principle. -/
theorem unity_by_indiscernibles (u : NecessaryBeingsAlike Alike N)
    (p : IdentityOfIndiscernibles Alike) {x y : α} (hx : N x) (hy : N y) : x = y :=
  p x y (u x y hx hy)

/-- Clarke denies the principle (Fourth Reply: two drops exactly alike are two).
Without it the argument stops: two necessary beings alike in everything. So the
first argument for unity is Leibniz's, not Clarke's; Clarke's own route to one is
by place (`Clarke/Place.lean`) and by separability (`only_one_necessary`). -/
theorem unity_needs_indiscernibles :
    ∃ (Alike : Bool → Bool → Prop) (N : Bool → Prop),
      NecessaryBeingsAlike Alike N ∧ (∀ x, N x) ∧ ¬ IdentityOfIndiscernibles Alike :=
  ⟨fun _ _ => True, fun _ => True, fun _ _ _ _ => trivial, fun _ => trivial,
    fun p => by have := p true false trivial; cases this⟩

end Number

end Clarke
