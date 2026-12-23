import Spinoza.Freedom

/-! V, P21-P23, P29, P33 and P38 in time.

`Freedom.lean` states these steps with abstract predicates, so what P23 needs is
visible only as a missing hypothesis. Here the mind has a career, a body that
exists for a while, and the ideas that make it up at each moment. The steps are
checked against what the text says of that career: II, P13 (the object of the
mind is "the body existing in act, and nothing else"), II, D2 (what belongs to a
thing's essence is what, being given, the thing is given, and being taken away,
the thing is taken away), II, P8 corollary (an idea of something that endures
"involves" its existence besides being in God's attributes) and V, P21, P23
and P29. Latin: Gebhardt text, <https://www.thelatinlibrary.com/spinoza.html>;
English: Elwes. -/

namespace Spinoza.E5

/-- What an idea in God can be of: a body existing in act at a time (II, P13),
or a body's essence (V, P22). One idea to each object (II, P3, P7). -/
inductive Obj (Body : Type) where
  | acting (b : Body) (t : Nat)
  | essence (b : Body)

/-- The idea of a body's essence is eternal (V, P22); the idea of the body as
acting is tied to the time it is acting. -/
def Obj.eternal {Body : Type} : Obj Body → Prop
  | .essence _ => True
  | .acting _ _ => False

/-- One human body, which exists at t exactly when t < `lifespan`. -/
structure Career (Body : Type) where
  body : Body
  lifespan : Nat

variable {Body : Type} (c : Career Body)

/-- II, P13: at each moment the ideas that constitute the mind are the idea of the
body existing in act at that moment, "and nothing else". -/
def Career.constitutes (t : Nat) (i : Obj Body) : Prop :=
  t < c.lifespan ∧ i = .acting c.body t

/-- V, P21: after the body is gone nothing imagines or remembers; with II, P13 as
written, no idea constitutes the mind at all. -/
theorem constitutes_ends {t : Nat} (gone : c.lifespan ≤ t) (i : Obj Body) :
    ¬ c.constitutes t i :=
  fun h => Nat.not_lt.2 gone h.1

/-- **P23 against II, P13.** The idea of the body's essence, the one P22 gives,
never constitutes the mind, since II, P13 allows only the idea of the body in act.
So P23's "something of the mind remains" cannot be read as "an idea constituting the
mind remains". -/
theorem essence_never_constitutes (t : Nat) :
    ¬ c.constitutes t (.essence c.body) :=
  fun h => nomatch h.2

/-- The mind is given at t when the body exists. -/
def Career.mindIsGiven (t : Nat) : Prop := t < c.lifespan

/-- D2, read with times: an idea belongs to the mind's essence when it is given
exactly when the mind is ("being given, the thing is given; being taken away, the
thing is taken away"). -/
def Career.essentialByD2 (present : Nat → Prop) : Prop :=
  ∀ t, present t ↔ c.mindIsGiven t

/-- **P23 against II, D2.** The idea of the body's essence is given at every time
(P22: eternal), and the mind only while the body lasts. So by D2 as written the
essence idea does not belong to the mind's essence; P23's "pertinet ad essentiam
mentis" needs a weaker sense of "belongs". -/
theorem essence_idea_not_essential_by_d2 :
    ¬ c.essentialByD2 (fun _ => True) :=
  fun h => Nat.lt_irrefl _ ((h c.lifespan).1 trivial)

/-- The reading of "belongs" that does give P23 is that the idea of the body in act
*involves* the idea of its essence (II, P8 corollary: an idea of what endures
involves its existence besides being in God's attributes; and the scholium to P23:
the mind, "so far as it involves the essence of the body under the form of
eternity", is eternal). This is which ideas an idea involves, left as a parameter. -/
def Involving (Body : Type) := Obj Body → Obj Body → Prop

/-- Something of the mind is eternal: some idea involved in an idea that constitutes
the mind, at some time, is eternal. -/
def Remains (inv : Involving Body) : Prop :=
  ∃ t i j, c.constitutes t i ∧ inv i j ∧ j.eternal

/-- P23, given that the idea of the body in act involves the idea of its essence. -/
theorem p23_by_involvement (inv : Involving Body) (pos : 0 < c.lifespan)
    (h : ∀ b t, inv (.acting b t) (.essence b)) : Remains c inv :=
  ⟨0, .acting c.body 0, .essence c.body, ⟨pos, rfl⟩, h _ _, trivial⟩

/-- Without involvement, II, P13 and P22 leave nothing of the mind eternal: the
essence idea is in God, and the mind's ideas involve nothing. -/
theorem p23_needs_involvement :
    ∃ (c : Career Unit), ∃ inv : Involving Unit,
      0 < c.lifespan ∧ (∃ i : Obj Unit, i.eternal) ∧ ¬ Remains c inv :=
  ⟨⟨(), 3⟩, fun _ _ => False, by decide, ⟨.essence (), trivial⟩,
   fun h => by obtain ⟨_, _, _, _, hi, _⟩ := h; exact hi⟩

/-! ### P38: "the more it understands, the greater the part that remains" -/

/-- A mind's ideas of the second and third kinds, each listed with the number of
things it covers (a common notion covers many, II, P38). The part that remains is
the essence idea (P23) and one eternal idea for each of these (P29). -/
def understood (ideas : List Nat) : Nat := ideas.sum

def remaining (ideas : List Nat) : Nat := 1 + ideas.length

/-- If each idea covers one thing, the part that remains grows with what is
understood. -/
theorem p38_one_thing_each : ∀ ideas : List Nat, (∀ x ∈ ideas, x = 1) →
    understood ideas = ideas.length := by
  intro ideas
  induction ideas with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx : x = 1 := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [understood, List.sum_cons, List.length_cons] at *
    omega

/-- But a common notion covers many things in one idea: understanding two things
by one idea leaves the same part as understanding one. P38's "the more" needs a
measure that counts what is understood, not the ideas. -/
theorem p38_needs_a_measure :
    understood [1] < understood [2] ∧ remaining [1] = remaining [2] := by decide

/-! ### P33: eternity passing from cause to effect -/

/-- Something that is there at every time. -/
def Always (present : Nat → Prop) : Prop := ∀ t, present t

/-- I, A3 with a cause that is adequate (V, P31; III, D1: the effect is understood
through it alone): the effect is present whenever the cause is. Then an eternal
cause gives an eternal effect (P33, and the step to P32's love). -/
theorem p33_by_adequate_cause (cause effect : Nat → Prop)
    (adequate : ∀ t, cause t → effect t) (eternal : Always cause) : Always effect :=
  fun t => adequate t (eternal t)

/-- A3 alone says only that the effect follows from a determinate cause. If the
cause is one of two that together determine the effect, and the other is bounded in
time, the effect is bounded too, though one cause is eternal. -/
theorem p33_needs_adequacy :
    ∃ (eternalCause boundedCause effect : Nat → Prop),
      Always eternalCause ∧ (∀ t, effect t ↔ eternalCause t ∧ boundedCause t) ∧
      (∀ t, boundedCause t ↔ t < 3) ∧ ¬ Always effect :=
  ⟨fun _ => True, fun t => t < 3, fun t => t < 3, fun _ => trivial,
   fun t => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩, fun _ => Iff.rfl,
   fun h => absurd (h 3) (by decide)⟩

end Spinoza.E5
