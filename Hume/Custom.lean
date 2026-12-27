import Hume.Induction

/-! Sections V, VI and IX: custom, probability, the reason of animals. -/

namespace Hume.H5

/-- §5 ¶34. Belief that custom produces survives the discovery that no argument
supports it. -/
theorem a1 (argument custom believes : Prop) (by_custom : custom → believes)
    (habit : custom) (_noArgument : ¬ argument) : believes :=
  by_custom habit

/-- That needs custom to be indifferent to the discovery: a mind could drop a
habit on learning that nothing supports it. -/
structure Mind where
  habit : Nat
  rationalist : Bool

/-- A mind believes while it has the habit, unless it is a rationalist who has
learned that nothing argues for it. -/
def Mind.believes (m : Mind) (knowsNoArgument : Bool) : Prop :=
  1 ≤ m.habit ∧ ¬ (m.rationalist = true ∧ knowsNoArgument = true)

theorem a1_needs_independence :
    ∃ humean rationalist : Mind, humean.believes true ∧ ¬ rationalist.believes true ∧
      humean.habit = rationalist.habit :=
  ⟨⟨5, false⟩, ⟨5, true⟩, by simp [Mind.believes], by simp [Mind.believes], rfl⟩

/-- §5 ¶35-36. Not reason, therefore custom: valid if there is no third thing. -/
theorem a2 {Cause : Type} (c reason custom : Cause) (only : c = reason ∨ c = custom)
    (notReason : c ≠ reason) : c = custom :=
  only.resolve_left notReason

inductive Cause | reason | custom | instinct
  deriving DecidableEq

/-- A third source of belief, an instinct that is neither argument nor repeated
experience, leaves "not reason" short of "custom". -/
theorem a2_needs_only_two :
    ∃ c : Cause, c ≠ .reason ∧ c ≠ .custom :=
  ⟨.instinct, by decide, by decide⟩

/-- §5 ¶36. Custom is said to be the only hypothesis that explains why a
thousand instances teach what one does not. Probability reckoned by Laplace's
rule also grows with the instances. -/
theorem a3_refutes_only (n : Nat) :
    (H4.succession n).1 * (H4.succession (n + 1)).2 <
      (H4.succession (n + 1)).1 * (H4.succession n).2 := by
  show (n + 1) * (n + 1 + 2) < (n + 1 + 1) * (n + 2)
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- §5 ¶37. If each belief not seen or remembered rests on another, and no chain
of grounds runs for ever, every belief rests in the end on something present. -/
theorem a4 {B : Type} (ground : B → B → Prop) (present : B → Prop)
    (grounded : ∀ b, ¬ present b → ∃ g, ground g b) (finite : WellFounded ground) (b : B) :
    ∃ p, present p ∧ (p = b ∨ Relation.TransGen ground p b) := by
  induction finite.apply b with
  | intro x _ ih =>
    by_cases h : present x
    · exact ⟨x, h, Or.inl rfl⟩
    · obtain ⟨g, hg⟩ := grounded x h
      obtain ⟨p, hp, hpg⟩ := ih g hg
      refine ⟨p, hp, Or.inr ?_⟩
      rcases hpg with rfl | hpg
      · exact .single hg
      · exact .tail hpg hg

/-- An endless chain grounds every belief with nothing present. -/
theorem a4_needs_finite :
    ∃ (ground : Nat → Nat → Prop) (present : Nat → Prop),
      (∀ b, ∃ g, ground g b) ∧ ∀ b, ¬ present b :=
  ⟨fun g b => g = b + 1, fun _ => False, fun b => ⟨b + 1, rfl⟩, fun _ h => h⟩

/-- §5 ¶39. If believing were having one more idea, and the mind can add any idea
to any thought, it could believe whatever it pleased. -/
theorem a5 {I : Type} (available believed : List I → Prop) (assent : I)
    (isIdea : ∀ c, assent ∈ c → believed c)
    (authority : ∀ c i, available c → available (i :: c))
    (c : List I) (h : available c) : ∃ c', available c' ∧ believed c' ∧ ∀ i ∈ c, i ∈ c' :=
  ⟨assent :: c, authority c assent h, isIdea _ (List.mem_cons_self ..),
    fun _ hi => List.mem_cons_of_mem _ hi⟩

/-- §5 ¶40. Belief as a livelier conception. It separates belief from fiction
only if no fiction is as lively as any belief. -/
theorem a6 {P : Type} (believed : P → Prop) (vivacity : P → Nat) (t : Nat)
    (def_ : ∀ p, believed p ↔ t ≤ vivacity p) (fiction belief : P)
    (hb : believed belief) (hf : ¬ believed fiction) : vivacity fiction < vivacity belief := by
  have h1 := (def_ belief).1 hb
  have h2 : ¬ t ≤ vivacity fiction := fun h => hf ((def_ fiction).2 h)
  omega

/-- §5 ¶41-44. That resemblance and contiguity enliven an idea does not by itself
show that the third relation does. -/
theorem a7 : ∃ enlivens : Fin 3 → Prop, enlivens 0 ∧ enlivens 1 ∧ ¬ enlivens 2 :=
  ⟨fun r => r ≠ 2, by decide, by decide, by simp⟩

/-- §5 ¶45. Nature would not trust so needful an act to fallible reason: if she
never trusts a needful act to anything fallible, this one is not reason's. -/
theorem a8 {M : Type} (needful fallible usedFor : M → Prop) (reason : M)
    (wisdom : ∀ m, needful m → usedFor m → ¬ fallible m) (errs : fallible reason)
    (vital : needful reason) : ¬ usedFor reason :=
  fun h => wisdom reason vital h errs

structure Faculty where
  errorsPerHundred : Nat
  vital : Bool

/-- Nature does lean on faculties that err: sight is needful and wrong one time in
a hundred. So "she would not trust it to anything fallible" is a premise about
her wisdom, not a fact. -/
theorem a8_needs_wisdom :
    ∃ sight : Faculty, sight.vital = true ∧ 0 < sight.errorsPerHundred :=
  ⟨⟨1, true⟩, rfl, by decide⟩

end Hume.H5

namespace Hume.H6

/-- §6 ¶46. A die with one figure on four faces and another on two: if every face
is alike probable, the first figure is the more probable. -/
theorem a1 : [true, true, true, true, false, false].count false <
    [true, true, true, true, false, false].count true := by decide

/-- §6 ¶46. The premise is needed: a loaded die favours the two faces. Each face is its figure
(`true` for the one on four faces) and its weight. -/
theorem a1_needs_equal_chances : ∃ die : List (Bool × Nat),
    die.countP (·.1) = 4 ∧ die.countP (!·.1) = 2 ∧
    ((die.filter (·.1)).map (·.2)).sum < ((die.filter (!·.1)).map (·.2)).sum :=
  ⟨[(true, 1), (true, 1), (true, 1), (true, 1), (false, 5), (false, 5)], by decide⟩

/-- §6 ¶47. Carrying a uniform past forward, if the cause goes on as it has. -/
theorem a2 (burned : History) (goesOn : ∀ i, burned i = burned 0) (first : burned 0 = true)
    (n : Nat) : burned n = true :=
  (goesOn n).trans first

/-- A cause that never yet failed can fail next. -/
theorem a2_needs_uniformity (n : Nat) :
    ∃ burned : History, (∀ i, i < n → burned i = true) ∧ burned n = false :=
  extend n (fun _ => true) false

end Hume.H6

namespace Hume.H9

/-- §9 ¶83-84. Animals infer without argument, so men do, if like performances
have like causes. -/
theorem a1 {Being Mechanism : Type} (infers : Being → Prop) (how : Being → Mechanism)
    (analogy : ∀ x y, infers x → infers y → how x = how y) (dog man : Being)
    (hd : infers dog) (hm : infers man) (m : Mechanism) (dogHow : how dog = m) :
    how man = m :=
  (analogy man dog hm hd).trans dogHow

inductive Being | dog | man
  deriving DecidableEq

inductive Mech | custom | argument
  deriving DecidableEq

/-- Both infer, by different means: the dog by custom, the man (so a rationalist
holds) by argument. Like performances need not have like causes. -/
theorem a1_needs_analogy :
    ∃ how : Being → Mech, how .dog ≠ how .man :=
  ⟨fun b => if b = .dog then .custom else .argument, by decide⟩

/-- §9 ¶84, note. One experiment can suffice, through a general habit that kinds
are uniform: a uniformity principle one level up. -/
theorem a2 {Kind Thing : Type} (kind : Thing → Kind) (does : Thing → Prop)
    (uniform : ∀ x y, kind x = kind y → (does x ↔ does y))
    (first next : Thing) (same : kind first = kind next) (seen : does first) : does next :=
  (uniform first next same).1 seen

/-- A kind that is not uniform in this: of two samples of one salt, one dissolves
and one does not (they differ in purity, which the kind does not record). -/
theorem a2_needs_uniform_kind :
    ∃ (kind : Nat → Nat) (does : Nat → Prop), kind 0 = kind 1 ∧ does 0 ∧ ¬ does 1 :=
  ⟨fun _ => 0, fun n => n = 0, rfl, rfl, by simp⟩

end Hume.H9
