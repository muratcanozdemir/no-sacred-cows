import Spinoza.Gaps

/-! Charitable formulations of propositions that fail as written, and proofs for
propositions that had none. The sources of the added premises are in
`literature.md`. -/

namespace Spinoza

namespace E1

/-- I, P36 with the demonstration's own citations kept: each thing expresses
God's power (P25 corollary, P34). The added premise is that no power is idle. -/
theorem p36_by_power {T : Type} (causes : T → T → Prop) (expresses hasPower : T → Prop)
    (p25c : ∀ x, expresses x) (p34 : ∀ x, expresses x → hasPower x)
    (notIdle : ∀ x, hasPower x → ∃ y, causes x y) (x : T) : ∃ y, causes x y :=
  notIdle x (p34 x (p25c x))

end E1

namespace E2

/-- II, P21: the mind's idea is united to the mind as the mind is to the body,
every idea being united to its object (P21, note). -/
theorem p21 {T : Type} (isIdeaOf united : T → T → Prop) {ideaOfMind mind : T}
    (note : ∀ i o, isIdeaOf i o → united i o) (p20 : isIdeaOf ideaOfMind mind) :
    united ideaOfMind mind :=
  note _ _ p20

/-- II, P22: the mind has the ideas of its affections (P12), and with each idea
it has, the idea of that idea (P20 and P21 for every mode of thought). -/
theorem p22 {E I : Type} (idea : E → I) (ideaOf : I → I) (inMind : I → Prop)
    (p12 : ∀ e, inMind (idea e)) (p20 : ∀ i, inMind i → inMind (ideaOf i)) (e : E) :
    inMind (ideaOf (idea e)) :=
  p20 _ (p12 e)

/-- II, P43: whoever has a true idea knows it, if the idea of an idea is that
idea itself (P21, note; *Emendation*, section 35). This needs no endless series
of ideas, so a finite mind can satisfy it. -/
theorem p43 {I : Type} (ideaOf : I → I) (mind true_ : I → Prop)
    (note : ∀ i, ideaOf i = i) (i : I) (has : mind i) (t : true_ i) :
    mind (ideaOf i) ∧ true_ (ideaOf i) := by
  rw [note]; exact ⟨has, t⟩

end E2

namespace E3

/-- III, P51: different people can be differently affected by one object. A mode
of the body follows from the natures of both bodies (II, the axiom after Lemma
III), and people are differently constituted (II, Post. 3). The object has to be
one that brings the difference out. -/
theorem p51_from_bodies {Man Constitution Object Affect : Type}
    (constitution : Man → Constitution) (response : Constitution → Object → Affect)
    (affect : Man → Object → Affect)
    (both : ∀ m o, affect m o = response (constitution m) o)
    (peter paul : Man) (o : Object)
    (bringsOut : response (constitution peter) o ≠ response (constitution paul) o) :
    affect peter o ≠ affect paul o := by
  rw [both, both]; exact bringsOut

end E3

namespace E4

/-- The joint power of the first n external causes. -/
def joint (power : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => joint power n + power n

theorem joint_lower (power : Nat → Nat) (man : Nat) (stronger : ∀ n, man < power n) :
    ∀ n, n * man ≤ joint power n
  | 0 => by simp [joint]
  | n + 1 => by
    have := joint_lower power man stronger n
    have := stronger n
    simp only [joint, Nat.add_mul, Nat.one_mul]; omega

/-- IV, P3 repaired: if the endless external causes act together and their powers
add, they exceed every multiple of a person's power. "Infinitely" is then what
Letter 12 calls exceeding every number. -/
theorem p3_joint (power : Nat → Nat) (man : Nat) (some_ : 0 < man)
    (stronger : ∀ n, man < power n) (k : Nat) : ∃ n, k * man < joint power n :=
  ⟨k + 1, Nat.lt_of_lt_of_le
    (by rw [Nat.add_mul, Nat.one_mul]; omega) (joint_lower power man stronger (k + 1))⟩

/-- IV, P33: people assailed by passions can differ in nature: passions differ
as their objects do (III, P56), and a passive person's state is the passion. -/
theorem p33_from_p56 {Man Object State : Type} (passion : Object → State)
    (assailedBy : Man → Object) (state : Man → State)
    (p56 : ∀ a b, passion a = passion b → a = b)
    (passive : ∀ m, state m = passion (assailedBy m))
    (peter paul : Man) (differ : assailedBy peter ≠ assailedBy paul) :
    state peter ≠ state paul :=
  fun h => differ (p56 _ _ (by rw [← passive, ← passive]; exact h))

/-- IV, P34: they can be contrary: two love what one alone can have, so each
strives to keep the other from it (III, P32). -/
theorem p34_from_rivalry {Man Thing : Type} (loves : Man → Thing → Prop)
    (oneOnly : Thing → Prop) (excludes contrary : Man → Man → Prop)
    (p32 : ∀ a b x, loves a x → loves b x → oneOnly x → excludes a b)
    (opposed : ∀ a b, excludes a b → excludes b a → contrary a b)
    {peter paul : Man} {x : Thing} (h : loves peter x) (k : loves paul x)
    (one : oneOnly x) : contrary peter paul :=
  opposed _ _ (p32 _ _ _ h k one) (p32 _ _ _ k h one)

/-- IV, P35 repaired: what reason seeks is understanding (P26, P27), and one
person's understanding takes nothing from another's (P36, which does not rest on
P35). So "good for each" need not be assumed outright. -/
theorem p35_by_p36 {Man Deed : Type} (does_ : Man → Deed → Prop)
    (goodFor : Man → Deed → Prop) (goodForNature understanding : Deed → Prop)
    (reason : ∀ m d, does_ m d → goodForNature d)
    (p27 : ∀ d, goodForNature d → understanding d)
    (p36 : ∀ d, understanding d → ∀ n, goodFor n d) :
    ∀ m n d, does_ m d → goodFor n d :=
  fun m n d h => p36 d (p27 d (reason m d h)) n

/-- IV, P72 goes through if what reason recommends cannot depend on the
circumstances. That is close to what was to be shown. -/
theorem p72_if_circumstance_free {Circumstance : Type}
    (recommendsDeceit : Circumstance → Prop)
    (same : ∀ c d, recommendsDeceit c → recommendsDeceit d)
    (ordinary : Circumstance) (never : ¬ recommendsDeceit ordinary) (threat : Circumstance) :
    ¬ recommendsDeceit threat :=
  fun h => never (same _ _ h)

end E4

end Spinoza
