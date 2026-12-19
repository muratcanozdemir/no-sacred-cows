import Descartes.Basic

/-! The sixth Meditation: imagination, the real distinction, the existence of
bodies, and the deceptions of nature. -/

namespace Descartes.D6

/-- ¶101. If God can make whatever involves no contradiction, and what I conceive
distinctly involves none, God can make it. -/
theorem a1 {P : Type} (conceived consistent godCan : P → Prop)
    (distinct : ∀ p, conceived p → consistent p) (power : ∀ p, consistent p → godCan p) :
    ∀ p, conceived p → godCan p :=
  fun p h => power p (distinct p h)

/-- ¶102. Where two conceptions differ and the pictures that go with them do not,
conceiving is not picturing. -/
theorem a2 {Figure Picture : Type} (conceive picture : Figure → Picture) (thousand myriad : Figure)
    (same : picture thousand = picture myriad) (differ : conceive thousand ≠ conceive myriad) :
    conceive ≠ picture :=
  fun h => differ (by rw [h]; exact same)

/-- ¶103. That a body would explain imagination does not show there is one: it may
be explained otherwise. -/
theorem a3 :
    ∃ (imagines body : Bool → Prop), (∀ w, body w → imagines w) ∧ ∃ w, imagines w ∧ ¬ body w :=
  ⟨fun _ => True, fun w => w = true, fun _ _ => trivial, false, trivial, Bool.false_ne_true⟩

/-- A mind and a body in several situations: where each is, and whether it
exists. -/
structure Worlds (W T : Type) where
  exists_ : W → T → Prop
  same : W → T → T → Prop
  refl : ∀ w a, same w a a
  necessary : ∀ w v a b, same w a b → same v a b

/-- ¶109. If mind can be without body, and identity is not a matter of
circumstance, they are not one thing. -/
theorem a5 {W T : Type} (M : Worlds W T) (mind body : T) (w : W) (apart : W)
    (lives : M.exists_ apart mind) (without : ¬ M.exists_ apart body)
    (leibniz : ∀ v a b, M.same v a b → M.exists_ v a → M.exists_ v b) : ¬ M.same w mind body :=
  fun h => without (leibniz apart _ _ (M.necessary w apart _ _ h) lives)

/-- If two names could pick out one thing here and two elsewhere, that they can
come apart would not show that they are two. -/
theorem a5_needs_rigid :
    ∃ (pick : Bool → Bool × Bool), (pick true).1 = (pick true).2 ∧ (pick false).1 ≠ (pick false).2 :=
  ⟨fun w => (true, w), rfl, by decide⟩

/-- Conceiving each without the other shows only that nothing in the conceiving
ties them. It does not make a situation where they are apart. -/
theorem a5_refutes_conceive :
    ∃ (conceivable possible : Bool → Prop), (∀ p, possible p → conceivable p) ∧
      conceivable false ∧ ¬ possible false :=
  ⟨fun _ => True, fun p => p = true, fun _ _ => trivial, trivial, Bool.false_ne_true⟩

/-- ¶109. "I notice nothing else in my essence, so there is nothing else." What I
notice may be part of what there is. -/
theorem a6_refutes_noticed :
    ∃ (noticed essential : Bool → Prop), (∀ p, noticed p → essential p) ∧
      ∃ p, essential p ∧ ¬ noticed p :=
  ⟨fun p => p = true, fun _ => True, fun _ _ => trivial, false, trivial, Bool.false_ne_true⟩

/-- ¶110. What cannot be conceived without understanding is a mode of it, if
conceptual need shows inherence; and a mode of a mode of me is in me. -/
theorem a7 {T : Type} (needs modeOf : T → T → Prop) (shows : ∀ a b, needs a b → modeOf a b)
    (through : ∀ a b c, modeOf a b → modeOf b c → modeOf a c) (imagining understanding me : T)
    (h : needs imagining understanding) (mine : modeOf understanding me) : modeOf imagining me :=
  through _ _ _ (shows _ _ h) mine

/-- A child cannot be conceived without a parent and is no mode of one. -/
theorem a7_needs_inherence :
    ∃ needs inheres : Bool → Bool → Prop, needs true false ∧ ¬ inheres true false :=
  ⟨fun _ _ => True, fun a b => a = b, trivial, by decide⟩

/-- ¶110. If every power in a thinking thing presupposes thought, a power that
does not is not in me. -/
theorem a8 {Power : Type} (inMe presupposesThought : Power → Prop)
    (mental : ∀ p, inMe p → presupposesThought p) (active : Power)
    (not_ : ¬ presupposesThought active) : ¬ inMe active :=
  fun h => not_ (mental _ h)

/-- ¶38 allowed a power in me unknown to me that produces ideas without my will.
Nothing about being unwilled says it presupposes thought, or that it does not. -/
theorem a8_needs_mental :
    ∃ inMe presupposesThought : Unit → Prop, inMe () ∧ ¬ presupposesThought () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

inductive Source | god | higher | body

/-- ¶110. My ideas of bodies come from God, from a creature above body, or from
bodies. God would be a deceiver in the first two cases. So from bodies. -/
theorem a9 (source : Source) (deceit : Prop) (veracious : ¬ deceit)
    (god : source = .god → deceit) (higher : source = .higher → deceit) : source = .body := by
  cases source with
  | god => exact absurd (god rfl) veracious
  | higher => exact absurd (higher rfl) veracious
  | body => rfl

/-- The premise that carries it is that to leave a strong belief uncorrected is
to deceive. -/
theorem a9_needs_correction :
    ∃ (source : Source) (deceit : Prop), ¬ deceit ∧ source ≠ .body :=
  ⟨.god, False, id, fun h => Source.noConfusion h⟩

/-- ¶111-112. What nature teaches is God's ordering, and God orders nothing
wholly false. -/
theorem a10 {T : Type} (natural ordered whollyFalse : T → Prop)
    (byGod : ∀ t, natural t → ordered t) (veracious : ∀ t, ordered t → ¬ whollyFalse t)
    (t : T) (h : natural t) : ¬ whollyFalse t :=
  veracious _ (byGod _ h)

theorem a10_needs_ordering :
    ∃ natural someTruth : Unit → Prop, natural () ∧ ¬ someTruth () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- ¶113. A mind merely lodged in a body would learn of damage by understanding.
I learn of it by pain. So I am not merely lodged. -/
theorem a11 (lodged byUnderstanding : Prop) (pilot : lodged → byUnderstanding)
    (pain : ¬ byUnderstanding) : ¬ lodged :=
  fun h => pain (pilot h)

/-- ¶114. If the perceiver is the same and the sensations differ, what excites
them differs. -/
theorem a12 {Cause Sensation : Type} (excites : Cause → Sensation) (a b : Cause)
    (differ : excites a ≠ excites b) : a ≠ b :=
  fun h => differ (h ▸ rfl)

/-- One cause can give different sensations to a perceiver in different states. -/
theorem a12_needs_same_perceiver :
    ∃ excites : Bool → Unit → Bool, excites true () ≠ excites false () :=
  ⟨fun state _ => state, by decide⟩

/-- ¶119. What has parts and what has none are not one. -/
theorem a14 {T : Type} (divisible : T → Prop) (mind body : T) (b : divisible body)
    (m : ¬ divisible mind) : mind ≠ body :=
  fun h => m (h ▸ b)

/-- That I can distinguish no parts in myself is not that there are none. -/
theorem a14_needs_insight :
    ∃ (parts discerned : Fin 2 → Prop), (∀ p, ¬ discerned p) ∧ (∃ p, parts p) :=
  ⟨fun _ => True, fun _ => False, fun _ => id, 0, trivial⟩

/-! ¶120-123: the nerves. The mind gets one signal, the motion in the brain, and
the same motion can come from the foot or from along the way. -/

/-- A sensation is chosen for each signal. If two causes give one signal, no
choice is right for both. -/
theorem a15 {Cause Signal : Type} (nerve : Cause → Signal) (foot back : Cause)
    (same : nerve foot = nerve back) (differ : foot ≠ back) :
    ¬ ∃ feel : Signal → Cause, ∀ c, feel (nerve c) = c :=
  fun ⟨feel, right⟩ => differ (by rw [← right foot, ← right back, same])

/-- How often a choice is right, when one signal comes `n` times from the foot and
`m` times from elsewhere. -/
def rightAt (n m : Nat) (sayFoot : Bool) : Nat := if sayFoot then n else m

/-- Saying "foot" is the best that can be done when the foot is the usual
cause. -/
theorem a15_best (n m : Nat) (usual : m ≤ n) (say : Bool) : rightAt n m say ≤ rightAt n m true := by
  cases say <;> simp [rightAt, usual]

/-- ¶123. It is better to be misled in the rare case than in the common one. -/
theorem a16 (n m : Nat) (usual : m < n) : rightAt n m false < rightAt n m true := by
  simpa [rightAt] using usual

/-- With a signal of its own for each cause there need be no error at all. So the
excuse needs that God could not give the body more distinct nerves. -/
theorem a16_needs_one_channel :
    ∃ (nerve : Bool → Bool) (feel : Bool → Bool), ∀ c, feel (nerve c) = c :=
  ⟨id, id, fun _ => rfl⟩

/-- ¶124. Where a dream could hang together with my memory as waking does, that
my experiences hang together does not show that I am awake. -/
theorem a17 {W E : Type} (seen : W → E) (awake : W → Prop) (now dream : W)
    (coherent : seen dream = seen now) (asleep : ¬ awake dream) : ¬ Certain seen awake now :=
  fun h => asleep (h dream coherent)

/-- It does where no dream hangs together so. That is the premise God's veracity
is asked to supply. -/
theorem a17_needs_no_coherent_dream {W E : Type} (seen : W → E) (awake : W → Prop) (now : W)
    (none : ∀ d, seen d = seen now → awake d) : Certain seen awake now :=
  none

end Descartes.D6
