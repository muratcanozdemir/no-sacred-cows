import Descartes.Basic

/-! The third Meditation: the rule of truth, ideas and their causes, and God. -/

namespace Descartes.D3

/-- ¶30. The first certainty is clear and distinct. If certainty rested on that
alone, so that whatever is as clear is as certain, and what is certain is true,
then all that is clear is true. -/
theorem a1 {P : Type} (clear certain true_ : P → Prop) (cogito : P)
    (alone : ∀ p q, clear p → clear q → certain p → certain q)
    (factive : ∀ p, certain p → true_ p) (hc : clear cogito) (cc : certain cogito) :
    ∀ p, clear p → true_ p :=
  fun _ h => factive _ (alone _ _ hc h cc)

/-- The first certainty has something besides: it is true wherever it is thought.
Something else can be just as clear and false. -/
theorem a1_needs_only_ground :
    ∃ (clear certain true_ : Bool → Prop),
      clear true ∧ certain true ∧ (∀ p, certain p → true_ p) ∧ clear false ∧ ¬ true_ false :=
  ⟨fun _ => True, fun p => p = true, fun p => p = true, trivial, rfl, fun _ h => h, trivial,
    Bool.false_ne_true⟩

/-- ¶31. What I am certain of by the senses alone is fixed by what appears. What
two situations that appear alike disagree about, such as whether the appearance
has a source outside, I did not clearly perceive. -/
theorem a2 {W E : Type} (seen : W → E) (outside : W → Prop) (now demon : W)
    (same : seen demon = seen now) (none : ¬ outside demon) : ¬ Certain seen outside now :=
  fun h => none (h demon same)

/-- ¶32. Each thing I attend to may be beyond doubt while the rule that all such
things are true is not. -/
theorem a3 :
    ∃ (seen : Option Nat → Option Nat) (holds : Nat → Option Nat → Prop),
      (∀ n, Certain seen (fun w => w = some n → holds n w) (some n)) ∧
      ¬ Certain seen (fun w => ∀ n, holds n w) none :=
  ⟨id, fun n w => w = some n, fun _ _ _ h => h,
    fun h => by have := h none rfl 0; simp at this⟩

/-- ¶34. That I picture a chimera is true whenever I take myself to, whether or
not there are chimeras. -/
theorem a4 {W : Type} (pictures judges chimera : W → Prop) (reflective : ∀ w, judges w ↔ pictures w)
    (w₀ : W) (none : ¬ chimera w₀) (does : judges w₀) : pictures w₀ ∧ ¬ chimera w₀ :=
  ⟨(reflective _).1 does, none⟩

/-- ¶36-38. An idea may come unbidden and from within: a source I do not command
need not be outside me. -/
theorem a5 :
    ∃ (willed outside : Bool → Prop), ∃ idea, ¬ willed idea ∧ ¬ outside idea :=
  ⟨fun _ => False, fun _ => False, true, id, id⟩

/-- ¶39. Two ideas of one sun that give it different sizes cannot both be like
it. -/
theorem a6 (sun senses astronomy : Nat) (differ : senses ≠ astronomy) :
    senses ≠ sun ∨ astronomy ≠ sun := by omega

/-- ¶42. If whatever is in an effect was in its cause, the effect has no more
than the cause. -/
theorem a7 {Feature Thing : Type} (has : Thing → Feature → Prop) (cause effect : Thing)
    (transmits : ∀ f, has effect f → has cause f) : ¬ ∃ f, has effect f ∧ ¬ has cause f :=
  fun ⟨f, e, n⟩ => n (transmits f e)

/-- "Nothing comes from nothing" gives an effect a cause. It does not give the
cause what the effect has. Two features jointly yield a third that neither is. -/
theorem a7_needs_transmission :
    ∃ (has : Fin 3 → Fin 3 → Prop) (causes : Fin 3 → Fin 3 → Prop),
      (∀ e, ∃ c, causes c e) ∧ causes 0 2 ∧ causes 1 2 ∧ has 2 2 ∧ ¬ has 0 2 ∧ ¬ has 1 2 :=
  ⟨fun t f => t = f, fun c e => c = 0 ∨ c = 1 ∨ e ≠ 2, fun _ => ⟨0, Or.inl rfl⟩, Or.inl rfl,
    Or.inr (Or.inl rfl), rfl, by decide, by decide⟩

/-- Ranks of reality, as ¶41 and ¶50 have them. -/
inductive Rank | mode | finite | infinite
  deriving DecidableEq

def Rank.val : Rank → Nat
  | .mode => 0
  | .finite => 1
  | .infinite => 2

/-- ¶42. With the principle for ideas, the cause of an idea has formally at least
the rank that the idea represents. -/
theorem a8 {Idea Thing : Type} (shows : Idea → Rank) (formal : Thing → Rank)
    (causes : Thing → Idea → Prop) (some_ : ∀ i, ∃ t, causes t i)
    (adequate : ∀ t i, causes t i → (shows i).val ≤ (formal t).val) (i : Idea) :
    ∃ t, (shows i).val ≤ (formal t).val :=
  (some_ i).elim fun t h => ⟨t, adequate t i h⟩

/-- A description, built from the finite by saying what something is not. -/
inductive Desc
  | upTo (n : Nat)
  | not (d : Desc)

def Desc.holds : Desc → Nat → Prop
  | .upTo n, k => k ≤ n
  | .not d, k => ¬ d.holds k

/-- A finite description can represent what has no bound: "more than none" holds
of endlessly many, though the description is two symbols long. So the principle
for ideas does not come from how representation by description works. -/
theorem a8_refutes_from_description :
    ∃ d : Desc, ∀ bound, ∃ k, bound < k ∧ d.holds k :=
  ⟨.not (.upTo 0), fun b => ⟨b + 1, Nat.lt_succ_self b, Nat.not_succ_le_zero b⟩⟩

/-- ¶43. If every chain of ideas got from ideas comes to an end, there is a first
idea, not got from an idea. -/
theorem a9 {Idea : Type} (from_ : Idea → Idea → Prop) (ends : WellFounded from_) (i : Idea) :
    ∃ first : Idea, ∀ j, ¬ from_ j first := by
  induction i using ends.induction with
  | _ i ih =>
    by_cases h : ∃ j, from_ j i
    · exact h.elim fun j hj => ih j hj
    · exact ⟨i, fun j hj => h ⟨j, hj⟩⟩

/-- Without that, each idea may come from an earlier one for ever. -/
theorem a9_needs_end : ∃ from_ : Nat → Nat → Prop, ∀ i, ∃ j, from_ j i :=
  ⟨fun j i => j = i + 1, fun i => ⟨i + 1, rfl⟩⟩

/-- ¶47-49. A substance outranks a mode, so what my ideas of bodies show as mere
modes could come from me. -/
theorem a10 (shown : Rank) (mode : shown = .mode) : shown.val ≤ Rank.finite.val := by
  subst mode; decide

/-- ¶48. An idea that shows nothing real asks for no reality in its cause. -/
theorem a11 (cause : Nat) : 0 ≤ cause :=
  Nat.zero_le _

/-- ¶50-51. My idea of God shows the infinite; I am finite; so its cause is not
me and is infinite. -/
theorem a12 {Thing : Type} (formal : Thing → Rank) (causes : Thing → Prop) (me : Thing)
    (finite : formal me = .finite) (cause : ∃ t, causes t)
    (adequate : ∀ t, causes t → Rank.infinite.val ≤ (formal t).val) :
    ∃ god, god ≠ me ∧ formal god = .infinite := by
  obtain ⟨t, h⟩ := cause
  have r := adequate t h
  have inf : formal t = .infinite := by
    revert r; cases formal t <;> decide
  exact ⟨t, fun e => by rw [e, finite] at inf; exact Rank.noConfusion inf, inf⟩

/-- ¶52. "I could not know that I lack unless I had the idea of the perfect." To
see that something is wanting it is enough to see that something is greater, and
that can go on with nothing greatest. -/
theorem a13_refutes_needs_perfect :
    (∀ me : Nat, ∃ better, me < better) ∧ ¬ ∃ perfect : Nat, ∀ n, n ≤ perfect :=
  ⟨fun m => ⟨m + 1, Nat.lt_succ_self m⟩,
    fun ⟨p, h⟩ => Nat.not_succ_le_self p (h (p + 1))⟩

/-- ¶53. An idea materially false shows as real what is nothing. What is clear
shows something real. The idea of God is clear. -/
theorem a14 {Idea : Type} (clear real materiallyFalse : Idea → Prop)
    (false_ : ∀ i, materiallyFalse i → ¬ real i) (rule : ∀ i, clear i → real i)
    (god : Idea) (h : clear god) : ¬ materiallyFalse god :=
  fun f => false_ _ f (rule _ h)

/-- ¶54-55. What grows by degrees has at each stage only so much: there is always
more to get. -/
theorem a15 (knows : Nat → Nat) (stage : Nat) : ∃ more, knows stage < more :=
  ⟨knows stage + 1, Nat.lt_succ_self _⟩

/-- ¶57-58. Had I made myself, and would whoever can make a thinking substance
give it any perfection, and do I lack one I want, then I did not. -/
theorem a16 {Being P : Type} (made : Being → Being → Prop) (has wants : Being → P → Prop)
    (me : Being) (gives : made me me → ∀ p, wants me p → has me p) (p : P)
    (want : wants me p) (lack : ¬ has me p) : ¬ made me me :=
  fun h => lack (gives h p want)

/-- Making a substance and giving it knowledge may be different powers. -/
theorem a16_needs_one_power :
    ∃ (canExist canKnow : Bool → Prop), canExist true ∧ ¬ canKnow true :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- ¶59. If whatever exists at a time has then a cause of its existing, and to
cause a thing to exist at any time is to create it, something creates me now. -/
theorem a17 {Time Cause : Type} (exists_ : Time → Prop) (causes creates : Cause → Time → Prop)
    (reason : ∀ t, exists_ t → ∃ c, causes c t) (conserving : ∀ c t, causes c t → creates c t)
    (now : Time) (am : exists_ now) : ∃ c, creates c now :=
  (reason _ am).elim fun c h => ⟨c, conserving c _ h⟩

/-- That the moments are independent says only that any history of being and not
being is open. A thing may then go on with no cause at all. -/
theorem a17_needs_reason :
    ∃ (exists_ : Nat → Prop) (causes : Empty → Nat → Prop),
      (∀ t, exists_ t) ∧ ∀ t, ¬ ∃ c, causes c t :=
  ⟨fun _ => True, fun _ _ => True, fun _ => trivial, fun _ ⟨c, _⟩ => nomatch c⟩

/-- ¶60. If nothing is in me that I am not aware of, and I am aware of no power to
keep myself in being, I have none. -/
theorem a18 {Power : Type} (mine aware keeps : Power → Prop)
    (transparent : ∀ p, mine p → aware p) (none : ∀ p, aware p → ¬ keeps p) :
    ¬ ∃ p, mine p ∧ keeps p :=
  fun ⟨p, m, k⟩ => none p (transparent p m) k

/-- ¶38 and ¶107 leave open that I have a faculty unknown to me. Grant one, and
the premise of ¶60 is false. -/
theorem a18_refutes_transparency {Power : Type} (mine aware : Power → Prop)
    (unknown : ∃ p, mine p ∧ ¬ aware p) : ¬ ∀ p, mine p → aware p :=
  fun h => unknown.elim fun p ⟨m, n⟩ => n (h p m)

theorem a18_needs_transparency :
    ∃ mine aware keeps : Bool → Prop,
      (∀ p, aware p → ¬ keeps p) ∧ ∃ p, mine p ∧ keeps p :=
  ⟨fun _ => True, fun p => p = false, fun p => p = true,
    fun _ a k => Bool.false_ne_true (a.symm.trans k), true, trivial, rfl⟩

/-- ¶61-62. If the chain of what keeps what in being ends, something in it is kept
by nothing else. -/
theorem a19 {Being : Type} (keeps : Being → Being → Prop) (ends : WellFounded keeps) (me : Being) :
    ∃ first : Being, ∀ b, ¬ keeps b first :=
  D3.a9 keeps ends me

theorem a19_needs_end : ∃ keeps : Nat → Nat → Prop, ∀ b, ∃ k, keeps k b :=
  a9_needs_end

/-- ¶63. If the unity of the perfections is itself one of those shown, and a cause
has whatever is shown, the cause has that unity: several partial causes will not
do. -/
theorem a20 {Feature Cause : Type} (shown : Feature → Prop) (has : Cause → Feature → Prop)
    (unity : Feature) (inIdea : shown unity)
    (one : ∃ c, ∀ f, shown f → has c f) : ∃ c, has c unity :=
  one.elim fun c h => ⟨c, h _ inIdea⟩

/-- ¶65. An idea that is from the senses, made by me, or innate, and is neither of
the first two, is innate. -/
theorem a21 {Idea : Type} (sensed made innate : Idea → Prop)
    (three : ∀ i, sensed i ∨ made i ∨ innate i) (god : Idea) (s : ¬ sensed god) (m : ¬ made god) :
    innate god :=
  (three god).elim (fun h => absurd h s) fun h => h.elim (fun k => absurd k m) id

/-- "I can neither add to it nor take from it" does not show that I did not make
it. What I build by a rule may admit of no change and still be built. -/
theorem a21_needs_alterable :
    ∃ (made alterable : Unit → Prop), made () ∧ ¬ alterable () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- ¶67. If all deceit springs from a defect and God has none, God does not
deceive. -/
theorem a22 {Being : Type} (deceives defective : Being → Prop)
    (springs : ∀ b, deceives b → defective b) (god : Being) (perfect : ¬ defective god) :
    ¬ deceives god :=
  fun h => perfect (springs _ h)

/-- A physician may deceive out of no defect. The premise is not a truth of
logic. -/
theorem a22_needs_defect :
    ∃ deceives defective : Unit → Prop, deceives () ∧ ¬ defective () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

end Descartes.D3
