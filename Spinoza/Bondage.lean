import Spinoza.Emotions

/-! Part IV. Checked against the Elwes translation.

One theorem per proposition, named after it. Hypotheses are what the
demonstration cites, plus whatever else it was found to need. A theorem whose
hypotheses nearly state its conclusion records that the demonstration does. -/

namespace Spinoza.E4

/-! ### P1-P8: the power of passions -/

/-- P1: what is true does not remove the positive part of a false idea by being
true. A true idea has that positive part too (II, P32-P33), so it would be
removed by its own truth, against III, P4. (The translation cites IV, P3.) -/
theorem p1 {Idea : Type} (true_ : Idea → Prop) (removes : Idea → Idea → Prop)
    (byTruth : ∀ t f, true_ t → removes t f → removes t t)
    (p4 : ∀ t, ¬ removes t t) (f t : Idea) (ht : true_ t) : ¬ removes t f :=
  fun h => p4 t (byTruth t f ht h)

/-- P2: we are passive so far as we are a part that cannot be conceived without
the others. -/
theorem p2 (passive partialCause part : Prop) (def2 : passive ↔ partialCause)
    (def1 : partialCause ↔ part) : passive ↔ part :=
  def2.trans def1

/-- P3, the part that follows from the axiom: nothing is strongest. -/
theorem p3 {T : Type} (stronger : T → T → Prop) (ax : ∀ x, ∃ y, stronger y x)
    (man : T) : ∃ a b, stronger a man ∧ stronger b a :=
  let ⟨a, ha⟩ := ax man
  let ⟨b, hb⟩ := ax a
  ⟨a, b, ha, hb⟩

/-- "Infinitely surpassed" does not follow. Give thing n the power
(n+1)/(n+2): each is surpassed by the next, and none reaches 1, twice the power
of the first. -/
theorem p3_needs_unbounded :
    ∀ n : Nat, (n + 1) * (n + 3) < (n + 2) * (n + 2) ∧ n + 1 < n + 2 := by
  intro n
  refine ⟨?_, by omega⟩
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-! #### P4: the reductio

Suppose a person could undergo only changes of which they are the adequate cause.
They could then not die (III, P4). What keeps them alive is their own finite
power or the infinite power of Nature. Not their own (P3). So their survival
follows from God's nature, "in so far as it is regarded as affected by the idea"
of that person, and so (I, P21) they are infinite, which a part of God's power is
not. -/

section Reductio
variable {World Change : Type} (undergoes : World → Change → Prop)
  (adequate destroys : Change → Prop)

/-- The supposition: in every possible history, only self-caused changes. -/
def OnlyOwn : Prop := ∀ w c, undergoes w c → adequate c

/-- "He would not be able to die": in no possible history a destroying change. -/
def Undying : Prop := ∀ w c, undergoes w c → ¬ destroys c

/-- First step: nothing destroys itself (III, P4), so the supposition makes the
person undying. -/
theorem p4_undying (iii4 : ∀ c, destroys c → ¬ adequate c)
    (h : OnlyOwn undergoes adequate) : Undying undergoes destroys :=
  fun w c u d => iii4 c d (h w c u)

/-- P4. `fromGodAsMan`: the survival follows from God as affected by the idea of
this person. `fromAbsolute`: it follows from the absolute nature of an attribute,
which is what I, P21 is about. `bridge` takes one to the other; the
demonstration does not supply it. -/
theorem p4 {T : Type} (stronger : T → T → Prop) (person : T)
    (ownPowerSecures fromGodAsMan fromAbsolute infinite : Prop)
    (iii4 : ∀ c, destroys c → ¬ adequate c)
    (either : Undying undergoes destroys → ownPowerSecures ∨ fromGodAsMan)
    (p3 : ownPowerSecures → ∀ y, ¬ stronger y person)
    (ax : ∃ y, stronger y person)
    (bridge : fromGodAsMan → fromAbsolute)
    (i21 : fromAbsolute → infinite)
    (part : ¬ infinite) : ¬ OnlyOwn undergoes adequate :=
  fun h =>
    (either (p4_undying undergoes adequate destroys iii4 h)).elim
      (fun own => let ⟨y, s⟩ := ax; p3 own y s)
      (fun god => part (i21 (bridge god)))

end Reductio

/-- Without the bridge the supposition is consistent with every other premise. -/
theorem p4_needs_bridge :
    ∃ (undergoes : Unit → Unit → Prop) (adequate destroys : Unit → Prop)
      (stronger : Nat → Nat → Prop)
      (ownPowerSecures fromGodAsMan fromAbsolute infinite : Prop),
      (∀ c, destroys c → ¬ adequate c) ∧
      (Undying undergoes destroys → ownPowerSecures ∨ fromGodAsMan) ∧
      (ownPowerSecures → ∀ y, ¬ stronger y 0) ∧ (∃ y, stronger y 0) ∧
      (fromAbsolute → infinite) ∧ ¬ infinite ∧ OnlyOwn undergoes adequate :=
  ⟨fun _ _ => True, fun _ => True, fun _ => False, fun y x => x < y,
   False, True, False, False,
   fun _ h => h.elim, fun _ => Or.inr trivial, False.elim, ⟨1, Nat.one_pos⟩,
   id, id, fun _ _ _ => trivial⟩

/-- The bridge cannot be a general rule. If whatever follows from God as modified
by some finite thing followed from an attribute absolutely, I, P21 would leave no
finite things, against I, P28. -/
theorem p4_bridge_too_general {T : Type}
    (fromGodAsModified fromAbsolute infinite : T → Prop)
    (bridge : ∀ x, fromGodAsModified x → fromAbsolute x)
    (i21 : ∀ x, fromAbsolute x → infinite x)
    (i28 : ∃ x, fromGodAsModified x ∧ ¬ infinite x) : False :=
  let ⟨x, m, f⟩ := i28
  f (i21 x (bridge x m))

/-- Why the axiom alone will not do, and why God comes in: everything can have
something stronger, and all of it be held off by something stronger again, so
that none ever reaches the person. -/
theorem p4_shielded :
    ∃ (stronger : Nat → Nat → Prop) (reaches : Nat → Prop),
      (∀ x, ∃ y, stronger y x) ∧
      (∀ y, stronger y 0 → ∃ guard, stronger guard y) ∧
      ∀ y, stronger y 0 → ¬ reaches y :=
  ⟨fun y x => x < y, fun _ => False, fun x => ⟨x + 1, Nat.lt_succ_self x⟩,
   fun y _ => ⟨y + 1, Nat.lt_succ_self y⟩, fun _ _ h => h⟩

/-- A shorter route than Spinoza's: if something stronger does act on the person,
they undergo a change they are not the adequate cause of. The axiom gives only
that something can. -/
theorem p4_shortcut {T Change : Type} (stronger : T → T → Prop) (actsOn : T → T → Prop)
    (causes : T → Change → Prop) (man : T) (ax : ∃ y, stronger y man)
    (acts : ∀ y, stronger y man → actsOn y man)
    (effect : ∀ y, actsOn y man → ∃ c, causes y c) :
    ∃ y c, stronger y man ∧ causes y c :=
  let ⟨y, h⟩ := ax
  let ⟨c, hc⟩ := effect y (acts y h)
  ⟨y, c, h, hc⟩

/-- The axiom says only that something *can* destroy a person. -/
theorem p4_needs_action :
    ∃ (can does_ : Unit → Prop), (∃ y, can y) ∧ ¬ ∃ y, does_ y :=
  ⟨fun _ => True, fun _ => False, ⟨(), trivial⟩, fun ⟨_, h⟩ => h⟩

/-- P4 corollary and P5: a passion's strength is set by the outside cause
compared with us, not by our own endeavour alone. -/
theorem p5 (strength : Nat → Nat → Nat)
    (external : ∀ own, ∃ a b, strength own a ≠ strength own b) (own : Nat) :
    ¬ ∃ k, ∀ outside, strength own outside = k :=
  fun ⟨_, h⟩ =>
    let ⟨a, b, ne⟩ := external own
    ne ((h a).trans (h b).symm)

/-- P6: a passion can exceed the rest of a man's power. -/
theorem p6 (ownPower : Nat) (p3 : ∀ n : Nat, ∃ passion, n < passion) :
    ∃ passion, ownPower < passion :=
  p3 ownPower

/-- P7: only a contrary and stronger affect checks an affect. -/
theorem p7 {A : Type} (checks contrary stronger : A → A → Prop)
    (p5 : ∀ x y, checks x y → contrary x y) (ax : ∀ x y, checks x y → stronger x y)
    {x y : A} (h : checks x y) : contrary x y ∧ stronger x y :=
  ⟨p5 x y h, ax x y h⟩

/-- P7 corollary: and in the mind only through the idea of such a state. -/
theorem p7c {A I : Type} (checks : A → A → Prop) (ideaOf : A → I)
    (contraryStronger : A → A → Prop) (p7 : ∀ x y, checks x y → contraryStronger x y)
    {x y : A} (h : checks x y) : ∃ i, i = ideaOf x ∧ contraryStronger x y :=
  ⟨ideaOf x, rfl, p7 x y h⟩

/-- P8: knowledge of good and evil is pleasure or pain so far as we are
conscious of it, the idea being distinct from the affect only in conception. -/
theorem p8 {A : Type} (affect knowledge ideaOfAffect : A)
    (called : knowledge = ideaOfAffect) (ii21 : ideaOfAffect = affect) :
    knowledge = affect :=
  called.trans ii21

/-! ### P9-P13: time and modality

Intensity rises with what asserts the object's existence and falls with what
excludes it (II, P17). -/

def intensity (asserts excludes : Nat) : Nat := asserts - excludes

/-- P9: stronger when nothing excludes the cause's presence. -/
theorem p9 (a e : Nat) (h : 0 < e) (le : e ≤ a) : intensity a e < intensity a 0 := by
  unfold intensity; omega

/-- P9 corollary. -/
theorem p9c (a past : Nat) (h : 0 < past) (le : past ≤ a) :
    intensity a past < intensity a 0 :=
  p9 a past h le

/-- P10: the nearer, the stronger. -/
theorem p10 (a near far : Nat) (h : near < far) (le : far ≤ a) :
    intensity a far < intensity a near := by unfold intensity; omega

/-- P10 corollary: beyond what we can imagine distinctly, all equally faint. -/
theorem p10c (a limit x y : Nat) (hx : limit ≤ x) (hy : limit ≤ y) :
    intensity a (min x limit) = intensity a (min y limit) := by
  rw [Nat.min_eq_right hx, Nat.min_eq_right hy]

/-- P11: the necessary moves more than the possible or contingent, existence
being less denied of it. -/
theorem p11 (a other : Nat) (h : 0 < other) (le : other ≤ a) :
    intensity a other < intensity a 0 :=
  p9 a other h le

/-- P12: the possible more than the contingent, something asserting it. -/
theorem p12 (possible contingent excludes : Nat) (h : contingent < possible)
    (le : excludes ≤ contingent) :
    intensity contingent excludes < intensity possible excludes := by
  unfold intensity; omega

theorem p12c (a excluded : Nat) (h : 0 < excluded) (le : excluded ≤ a) :
    intensity a excluded < intensity a 0 :=
  p9 a excluded h le

/-- P13: the past more than the absent contingent. -/
theorem p13 (past contingent excludes : Nat) (h : contingent < past)
    (le : excludes ≤ contingent) :
    intensity contingent excludes < intensity past excludes :=
  p12 past contingent excludes h le

/-! ### P14-P18: why reason is weak -/

/-- P14: knowledge of good and evil checks an affect only as an affect. -/
theorem p14 {K : Type} (checks asTrue asAffect : K → Prop)
    (p1 : ∀ k, asTrue k → ¬ checks k) (two : ∀ k, checks k → asTrue k ∨ asAffect k) :
    ∀ k, checks k → asAffect k :=
  fun k h => (two k h).resolve_left fun t => p1 k t h

/-- P15: a desire from knowledge can be overpowered, its force being set by human
power and that of passions by causes that surpass it. -/
theorem p15 (fromReason : Nat) (p3 : ∀ n : Nat, ∃ passion, n < passion) :
    ∃ passion, fromReason < passion :=
  p3 fromReason

/-- P16: more easily when the good is future. -/
theorem p16 (present future passion : Nat) (p9 : future < present)
    (h : present ≤ passion) : future < passion := Nat.lt_of_lt_of_le p9 h

/-- P17: more easily still when contingent. -/
theorem p17 (future contingent passion : Nat) (p12 : contingent < future)
    (h : future < passion) : contingent < passion := Nat.lt_trans p12 h

/-- P18: desire from pleasure has our power and the outside cause; desire from
pain only ours. -/
theorem p18 (own outside fromJoy fromPain : Nat) (j : fromJoy = own + outside)
    (p : fromPain = own) (h : 0 < outside) : fromPain < fromJoy := by omega

/-- If III, P37 made desire equal to its affect, the same way for joy and pain,
it could not hold with P18. -/
theorem p18_against_p37 (desireJoy desirePain : Nat → Nat)
    (p37j : ∀ a, desireJoy a = a) (p37p : ∀ a, desirePain a = a)
    (p18 : ∀ a, 0 < a → desirePain a < desireJoy a) : False := by
  have := p18 1 Nat.one_pos
  rw [p37j, p37p] at this
  exact Nat.lt_irrefl 1 this

/-- But P37 only says each desire grows with its affect. That fits P18. -/
theorem p18_with_monotone_p37 :
    ∃ desireJoy desirePain : Nat → Nat,
      (∀ a b, a < b → desireJoy a < desireJoy b) ∧
      (∀ a b, a < b → desirePain a < desirePain b) ∧
      ∀ a, 0 < a → desirePain a < desireJoy a :=
  ⟨fun a => 2 * a, fun a => a, fun a b h => by show 2 * a < 2 * b; omega, fun _ _ h => h,
   fun a h => by show a < 2 * a; omega⟩

/-! ### P19-P28: virtue -/

/-- P19: each by the laws of his nature wants what he judges good and shuns what
he judges bad. -/
theorem p19 {T : Type} (good bad wants shuns : T → Prop) (p8g : ∀ x, good x → wants x)
    (p8b : ∀ x, bad x → shuns x) (x : T) :
    (good x → wants x) ∧ (bad x → shuns x) :=
  ⟨p8g x, p8b x⟩

/-- P20: virtue being power, more endeavour is more virtue. -/
theorem p20 (endeavour virtue : Nat → Nat) (def8 : ∀ m, virtue m = endeavour m)
    {a b : Nat} (h : endeavour a < endeavour b) : virtue a < virtue b := by
  rw [def8, def8]; exact h

/-- P21: to desire to live well is to desire to live: the desire is the person's
essence (definition of desire), which is the endeavour to persist (III, P7). -/
theorem p21 (desiresWell endeavoursToPersist desiresToBe : Prop)
    (def1 : desiresWell → endeavoursToPersist)
    (p7 : endeavoursToPersist → desiresToBe) (h : desiresWell) : desiresToBe :=
  p7 (def1 h)

/-- P22 and corollary: no virtue is prior to the endeavour, which is the
essence: one that were would make the essence prior to itself. -/
theorem p22 {T : Type} (prior : T → T → Prop) (essence endeavour : T)
    (irrefl : ¬ prior essence essence)
    (would : ∀ v, prior v endeavour → prior essence essence) :
    ∀ v, ¬ prior v endeavour :=
  fun v h => irrefl (would v h)

/-- P23: from inadequate ideas one is not said to act from virtue. -/
theorem p23 {Deed : Type} (inadequate passive virtuous : Deed → Prop)
    (p1 : ∀ d, inadequate d → passive d) (def8 : ∀ d, virtuous d → ¬ passive d) :
    ∀ d, inadequate d → ¬ virtuous d :=
  fun d h v => def8 d v (p1 d h)

/-- P24: to act from virtue is to act from reason, seeking one's advantage. -/
theorem p24 (virtuous ownLaws reason : Prop) (def8 : virtuous ↔ ownLaws)
    (p3 : ownLaws ↔ reason) : virtuous ↔ reason :=
  def8.trans p3

/-- P25: no one preserves himself for the sake of something else. -/
theorem p25 {T : Type} (forSakeOf : T → Prop) (basisOfVirtue : T → Prop)
    (would : ∀ x, forSakeOf x → basisOfVirtue x) (p22c : ∀ x, ¬ basisOfVirtue x) :
    ∀ x, ¬ forSakeOf x :=
  fun x h => p22c x (would x h)

/-- P26: what we endeavour from reason is to understand: it is the reasoning
mind's effort to persist (III, P7), and that mind's essence is understanding
(II, P40 note 2). -/
theorem p26 {T : Type} (fromReason reasoningEffort understanding : T → Prop)
    (p7 : ∀ x, fromReason x → reasoningEffort x)
    (ii40 : ∀ x, reasoningEffort x → understanding x) :
    ∀ x, fromReason x → understanding x :=
  fun x h => ii40 x (p7 x h)

/-- P27: we are certain of good only in what helps or hinders understanding. -/
theorem p27 {T : Type} (certainGood adequate aids : T → Prop)
    (ii41 : ∀ x, certainGood x → adequate x) (p26 : ∀ x, adequate x → aids x) :
    ∀ x, certainGood x → aids x :=
  fun x h => p26 x (ii41 x h)

/-- P28: the highest good is to know God, if God is the highest thing that can be
understood and good is measured by what is understood. -/
theorem p28 {T : Type} (rank good : T → Nat) (god : T) (highest : ∀ x, rank x ≤ rank god)
    (measure : ∀ x y, rank x ≤ rank y → good x ≤ good y) : ∀ x, good x ≤ good god :=
  fun x => measure x god (highest x)

/-! ### P29-P40: agreement among men -/

/-- P29: what has nothing in common with us can neither help nor harm. -/
theorem p29 {T : Type} (common affects : T → T → Prop)
    (ii6 : ∀ x y, affects x y → common x y) {x man : T} (h : ¬ common x man) :
    ¬ affects x man :=
  fun a => h (ii6 x man a)

/-- P30: nothing is bad for us through what it shares with us, since that would
be our nature diminishing itself (III, P4). -/
theorem p30 {Q : Type} (shared harms contrary : Q → Prop)
    (p4 : ∀ q, shared q → ¬ harms q) (else_ : ∀ q, harms q → ¬ shared q → contrary q) :
    ∀ q, harms q → ¬ shared q ∧ contrary q :=
  fun q h =>
    have n : ¬ shared q := fun s => p4 q s h
    ⟨n, else_ q h n⟩

/-- P31: what agrees with us is good, once "indifferent" is ruled out. -/
theorem p31 (agrees good bad : Prop) (p30 : agrees → ¬ bad)
    (notIndifferent : agrees → good ∨ bad) (h : agrees) : good :=
  (notIndifferent h).resolve_right (p30 h)

/-- P31 corollary: given P29 to P31, good is exactly what agrees. -/
theorem p31c {T : Type} (agrees different contrary good bad : T → Prop)
    (cases_ : ∀ x, agrees x ∨ different x ∨ contrary x)
    (p29 : ∀ x, different x → ¬ good x) (p30 : ∀ x, contrary x → bad x)
    (excl : ∀ x, ¬ (good x ∧ bad x)) (p31 : ∀ x, agrees x → good x) (x : T) :
    good x ↔ agrees x := by
  refine ⟨fun g => ?_, p31 x⟩
  rcases cases_ x with h | h | h
  · exact h
  · exact absurd g (p29 x h)
  · exact absurd ⟨g, p30 x h⟩ (excl x)

/-- P32: so far as passive, men do not agree by nature, agreement being in power
and not in lack of it. -/
theorem p32 (passion agreeInThat power : Prop) (inPower : agreeInThat → power)
    (lack : passion → ¬ power) (h : passion) : ¬ agreeInThat :=
  fun a => lack h (inPower a)

/-- P33: by passions men can differ in nature. -/
theorem p33 : ∃ affect : Bool → Unit → Bool, affect false () ≠ affect true () :=
  E3.p51

/-- P34: and can be contrary to one another. -/
theorem p34 : ∃ hates : Bool → Bool → Prop, hates false true ∧ hates true false :=
  ⟨fun _ _ => True, trivial, trivial⟩

/-- P35: living by reason, men necessarily agree: each does what is good for
human nature, hence for every man. -/
theorem p35 {Man Deed : Type} (does_ : Man → Deed → Prop) (goodForNature : Deed → Prop)
    (goodFor : Man → Deed → Prop)
    (reason : ∀ m d, does_ m d → goodForNature d)
    (each : ∀ d, goodForNature d → ∀ n, goodFor n d) :
    ∀ m n d, does_ m d → goodFor n d :=
  fun m n d h => each d (reason m d h) n

/-- The step "good for human nature, hence for each man" fails for a good only
one can have: each man's having it is good for him, not for the other. -/
theorem p35_needs_common_good :
    ∃ goodFor : Bool → Bool → Prop,
      (∀ m, goodFor m m) ∧ ¬ ∀ m n, goodFor n m :=
  ⟨fun man getter => man = getter, fun _ => rfl,
   fun h => Bool.noConfusion (h false true)⟩

/-- P35 corollaries: nothing is more useful to man than a man living by reason,
and men are most useful to each other when each seeks his own advantage. -/
theorem p35c {T : Type} (useful agreement : T → Nat) (rational : T)
    (p31c : ∀ a b, agreement a ≤ agreement b → useful a ≤ useful b)
    (p35 : ∀ a, agreement a ≤ agreement rational) : ∀ a, useful a ≤ useful rational :=
  fun a => p31c a rational (p35 a)

/-- P36: the highest good of the virtuous is common to all. -/
theorem p36 {Man Good : Type} (highest : Good → Prop) (knowGod : Good)
    (canHave : Man → Good → Prop) (p28 : ∀ g, highest g → g = knowGod)
    (ii47 : ∀ m, canHave m knowGod) : ∀ m g, highest g → canHave m g :=
  fun m g h => p28 g h ▸ ii47 m

/-- P37: what the virtuous want for themselves they want for others, others'
having it being useful to them. -/
theorem p37 {G : Type} (wantsSelf usefulIfShared wantsOthers : G → Prop)
    (p35 : ∀ g, wantsSelf g → usefulIfShared g)
    (p19 : ∀ g, usefulIfShared g → wantsOthers g) :
    ∀ g, wantsSelf g → wantsOthers g :=
  fun g h => p19 g (p35 g h)

/-- P38: what fits the body to affect and be affected in more ways is useful, the
more the more. -/
theorem p38 (capacity perception utility : Nat → Nat)
    (ii14 : ∀ a b, capacity a < capacity b → perception a < perception b)
    (p26 : ∀ a b, perception a < perception b → utility a < utility b)
    {a b : Nat} (h : capacity a < capacity b) : utility a < utility b :=
  p26 a b (ii14 a b h)

/-- P39: what keeps the body's proportion of motion and rest is good. -/
theorem p39 (keeps changes good bad destroyed : Prop) (p38 : keeps → good)
    (form : changes → destroyed) (dead : destroyed → bad) :
    (keeps → good) ∧ (changes → bad) :=
  ⟨p38, fun h => dead (form h)⟩

/-- P40: what makes for harmony is useful. -/
theorem p40 (harmony reason good discord bad : Prop) (p35 : harmony → reason)
    (p27 : reason → good) (conv : discord → bad) :
    (harmony → good) ∧ (discord → bad) :=
  ⟨fun h => p27 (p35 h), conv⟩

/-! ### P41-P58: which affects are good -/

/-- P41: pleasure is good in itself, pain bad. -/
theorem p41 (joy pain good bad : Prop) (p38g : joy → good) (p38b : pain → bad) :
    (joy → good) ∧ (pain → bad) :=
  ⟨p38g, p38b⟩

/-- P42: mirth, pleasure of all parts alike, is always good; melancholy bad. -/
theorem p42 (mirth melancholy keeps lessens good bad : Prop) (equal : mirth → keeps)
    (p39 : keeps → good) (down : melancholy → lessens) (p38 : lessens → bad) :
    (mirth → good) ∧ (melancholy → bad) :=
  ⟨fun h => p39 (equal h), fun h => p38 (down h)⟩

/-- P43: local pleasure can be excessive, and pain good by checking it. -/
theorem p43 (pleasure capacity pain : Nat) (h : capacity < pleasure)
    (enough : pleasure ≤ capacity + pain) : pleasure - pain ≤ capacity ∧ 0 < pain := by
  omega

/-- P44: so love and desire can be excessive. -/
theorem p44 (local_ capacity love : Nat) (is_ : love = local_) (p43 : capacity < local_) :
    capacity < love := by omega

/-- P45: hatred is never good, being an endeavour to destroy a man. -/
theorem p45 (hate destroys bad good : Prop) (p39 : hate → destroys)
    (p37 : destroys → bad) (excl : bad → ¬ good) (h : hate) : ¬ good :=
  excl (p37 (p39 h))

/-- P45 corollaries: what comes of hatred is bad: it aims at destroying a person
(III, P39), and that is bad (P37). -/
theorem p45c {A : Type} (fromHate aimsAtHarm bad : A → Prop)
    (p39 : ∀ a, fromHate a → aimsAtHarm a) (p37 : ∀ a, aimsAtHarm a → bad a) :
    ∀ a, fromHate a → bad a :=
  fun a h => p37 a (p39 a h)

/-- P46: one who lives by reason returns love for hatred, which alone removes it
(III, P43). -/
theorem p46 (hateBad avoidsInSelf avoidsInOthers returnsLove : Prop) (p45 : hateBad)
    (p19 : hateBad → avoidsInSelf) (p37 : avoidsInSelf → avoidsInOthers)
    (p43 : avoidsInOthers → returnsLove) : returnsLove :=
  p43 (p37 (p19 p45))

/-- P47: hope and fear are not good in themselves, neither being without pain. -/
theorem p47 (hope fear pain goodInItself : Prop) (fearPain : fear → pain)
    (def13 : hope → fear) (p41 : pain → ¬ goodInItself) :
    (hope → ¬ goodInItself) ∧ (fear → ¬ goodInItself) :=
  ⟨fun h => p41 (fearPain (def13 h)), fun h => p41 (fearPain h)⟩

/-- P48: over-esteem and disparagement are bad: by their definitions they are
against reason, and what is against reason is bad (P26, P27). -/
theorem p48 {A : Type} (overEsteem against bad : A → Prop)
    (def21 : ∀ a, overEsteem a → against a) (p27 : ∀ a, against a → bad a)
    (a : A) (h : overEsteem a) : bad a :=
  p27 a (def21 a h)

/-- P49: over-esteem tends to make its object proud. -/
theorem p49 (overrated pleased believes proud : Prop) (p41 : overrated → pleased)
    (p25 : pleased → believes) (def28 : believes → proud) (h : overrated) : proud :=
  def28 (p25 (p41 h))

/-- P50: in one led by reason pity is bad and useless: it is pain, and reason
does the good it does without it. -/
theorem p50 (pity pain bad helps reasonHelps : Prop) (def18 : pity → pain)
    (p41 : pain → bad) (p37 : reasonHelps) (same : reasonHelps → helps) (h : pity) :
    bad ∧ helps :=
  ⟨p41 (def18 h), same p37⟩

/-- P51: approval can arise from reason. -/
theorem p51 {A : Type} (approval joyful active : A → Prop)
    (p59 : ∃ a, approval a ∧ joyful a ∧ active a) : ∃ a, approval a ∧ active a :=
  let ⟨a, h, _, c⟩ := p59
  ⟨a, h, c⟩

/-- P52: self-approval can arise from reason, and that is the highest. -/
theorem p52 (distinct : Nat → Nat) (approval : Nat → Nat)
    (p53 : ∀ a b, distinct a ≤ distinct b → approval a ≤ approval b)
    (reason : Nat) (most : ∀ a, distinct a ≤ distinct reason) :
    ∀ a, approval a ≤ approval reason :=
  fun a => p53 a reason (most a)

/-- P53: humility is no virtue: it is pain, and what reason gives is not. -/
theorem p53 {A : Type} (humility pain active : A → Prop) (def26 : ∀ a, humility a → pain a)
    (p59 : ∀ a, active a → ¬ pain a) : ∀ a, humility a → ¬ active a :=
  fun a h act => p59 a act (def26 a h)

/-- P54: nor is repentance. -/
theorem p54 {A : Type} (repentance pain active : A → Prop)
    (def27 : ∀ a, repentance a → pain a) (p59 : ∀ a, active a → ¬ pain a) :
    ∀ a, repentance a → ¬ active a :=
  p53 repentance pain active def27 p59

/-- P55: extreme pride or dejection is extreme self-ignorance. -/
theorem p55 (self estimate : Nat) (far : Nat) (h : far < estimate - self ∨ far < self - estimate) :
    estimate ≠ self := by omega

/-- P56: and extreme weakness of spirit. -/
theorem p56 (ignorance virtue : Nat → Nat)
    (p24 : ∀ a b, ignorance a < ignorance b → virtue b < virtue a)
    (m : Nat) (most : ∀ a, a ≠ m → ignorance a < ignorance m) :
    ∀ a, a ≠ m → virtue m < virtue a :=
  fun a h => p24 a m (most a h)

/-- P57: the proud love flatterers and hate the high-minded. -/
theorem p57 {P : Type} (fosters checks seeks shuns : P → Prop)
    (p13g : ∀ x, fosters x → seeks x) (p13b : ∀ x, checks x → shuns x)
    (flatterer honest : P) (f : fosters flatterer) (c : checks honest) :
    seeks flatterer ∧ shuns honest :=
  ⟨p13g _ f, p13b _ c⟩

/-- P58: honour can arise from reason. Honour is joy in a deed of ours that we
believe others praise (definition 30); what the reasonable praise is honourable
(P37 note 1). The proposition says only that it *can* arise, so it is enough
that a reasonable agent may believe the praise is given: `belief` supplies such
a case. -/
theorem p58 {Deed : Type} (byReason rejoiced praised believedPraised : Deed → Prop)
    (some_ : ∃ d, byReason d ∧ rejoiced d)
    (p37 : ∀ d, byReason d → praised d)
    (belief : ∀ d, praised d → believedPraised d) :
    ∃ d, byReason d ∧ rejoiced d ∧ believedPraised d :=
  let ⟨d, r, j⟩ := some_
  ⟨d, r, j, belief d (p37 d r)⟩

/-- The belief is not idle: praiseworthy deeds done with joy are not yet honour.
This is no objection to P58, which claims a possibility. -/
theorem p58_needs_belief :
    ∃ (byReason rejoiced praised believedPraised : Unit → Prop),
      (∃ d, byReason d ∧ rejoiced d) ∧ (∀ d, byReason d → praised d) ∧
      ¬ ∃ d, byReason d ∧ rejoiced d ∧ believedPraised d :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => False,
   ⟨(), trivial, trivial⟩, fun _ _ => trivial, fun ⟨_, _, _, h⟩ => h⟩

/-! ### P59-P66: passion and reason -/

/-- P59: whatever a passion can bring us to do, reason could: pain only lessens
our power, so determines nothing reason could not; pleasure, so far as it
increases it, agrees with reason (P41, P43). -/
theorem p59 {Deed : Type} (byPassion fromPain fromPleasure byReason : Deed → Prop)
    (cases_ : ∀ d, byPassion d → fromPain d ∨ fromPleasure d)
    (pain_ : ∀ d, fromPain d → byReason d)
    (pleasure : ∀ d, fromPleasure d → byReason d)
    (d : Deed) (h : byPassion d) : byReason d :=
  (cases_ d h).elim (pain_ d) (pleasure d)

/-- P60: desire from a local affect does not serve the whole person: the part
prevails (P6) and will not undo its own power (III, P6) so that the others may
work. -/
theorem p60 {D : Type} (fromLocal partPrevails restoresOthers servesWhole : D → Prop)
    (p6 : ∀ d, fromLocal d → partPrevails d)
    (iii6 : ∀ d, partPrevails d → ¬ restoresOthers d)
    (whole : ∀ d, servesWhole d → restoresOthers d)
    (d : D) (h : fromLocal d) : ¬ servesWhole d :=
  fun s => iii6 d (p6 d h) (whole d s)

/-- P61: desire from reason cannot be excessive, or our nature would exceed
itself. -/
theorem p61 (desire nature : Nat) (adequate : desire ≤ nature) : ¬ nature < desire :=
  Nat.not_lt.mpr adequate

/-- P62: what reason conceives moves us equally, past, present or future: reason
conceives it under the same necessity whatever the time (II, P44 corollary 2),
and the affect goes with that conception. -/
theorem p62 {Time Idea Affect : Type} (conceived : Time → Idea)
    (affect : Idea → Affect) (ii44c : ∀ s t, conceived s = conceived t)
    (past present : Time) :
    affect (conceived past) = affect (conceived present) :=
  congrArg affect (ii44c past present)

/-- P63: one led by fear is not led by reason, the affects of reason being joy
and desire (III, P59). -/
theorem p63 {A : Type} (fear pain fromReason : A → Prop) (def13 : ∀ a, fear a → pain a)
    (p59 : ∀ a, fromReason a → ¬ pain a) : ∀ a, fear a → ¬ fromReason a :=
  E4.p53 fear pain fromReason def13 p59

/-- P63 corollary: from reason we seek good directly and shun evil indirectly. -/
theorem p63c {D : Type} (fromReason fromPain ofGood : D → Prop)
    (p59 : ∀ d, fromReason d → ¬ fromPain d) (p8 : ∀ d, ofGood d ∨ fromPain d) :
    ∀ d, fromReason d → ofGood d :=
  fun d h => (p8 d).resolve_right (p59 d h)

/-- P64: knowledge of evil is inadequate, being pain, which is passive. -/
theorem p64 {K : Type} (ofEvil pain passive inadequate : K → Prop)
    (p8 : ∀ k, ofEvil k → pain k) (def2 : ∀ k, pain k → passive k)
    (p3 : ∀ k, passive k → inadequate k) : ∀ k, ofEvil k → inadequate k :=
  fun k h => p3 k (def2 k (p8 k h))

/-- P64 corollary: a mind with only adequate ideas has no notion of evil. -/
theorem p64c {K : Type} (mind ofEvil inadequate : K → Prop)
    (p64 : ∀ k, ofEvil k → inadequate k) (only : ∀ k, mind k → ¬ inadequate k) :
    ∀ k, mind k → ¬ ofEvil k :=
  fun k m e => only k m (p64 k e)

/-- P65: of two goods the greater, of two evils the lesser. -/
theorem p65 (value : Nat → Nat) (chosen other : Nat)
    (best : value other ≤ value chosen) : ¬ value chosen < value other :=
  Nat.not_lt.mpr best

/-- P65 corollary and P66: with time making no difference (P62), a greater later
good is taken before a lesser present one. -/
theorem p66 {Time : Type} (worth : Nat → Time → Nat) (p62 : ∀ v s t, worth v s = worth v t)
    (now later : Time) {small big : Nat} (h : worth small now < worth big now) :
    worth small now < worth big later := by rwa [p62 big later now]

/-! ### P67-P73: the free man -/

/-- P67: the free man thinks of death least of all, if death is thought of only
through fear. -/
theorem p67 (free fears thinksOfDeath : Prop) (p63 : free → ¬ fears)
    (only : thinksOfDeath → fears) (h : free) : ¬ thinksOfDeath :=
  fun t => p63 h (only t)

/-- P68: those born free, while free, form no concept of good or evil, good
being conceived only relative to evil. -/
theorem p68 {K : Type} (mind ofGood ofEvil : K → Prop)
    (p64c : ∀ k, mind k → ¬ ofEvil k)
    (correlative : (∃ k, mind k ∧ ofGood k) → ∃ k, mind k ∧ ofEvil k) :
    ∀ k, mind k → ¬ ofGood k ∧ ¬ ofEvil k :=
  fun k m =>
    ⟨fun g =>
      let ⟨j, mj, e⟩ := correlative ⟨k, m, g⟩
      p64c j mj e,
     p64c k m⟩

/-- By P4 no man is wholly free, so read of actual men P68 is empty. -/
theorem p68_vacuous {Man : Type} (free concept : Man → Prop) (p4 : ∀ m, ¬ free m) :
    ∀ m, ¬ (free m ∧ concept m) :=
  fun m h => p4 m h.1

/-- P69: as much virtue declines a danger as overcomes it, daring and fear being
possibly equal. The virtue needed to check an affect is read as the least power
that exceeds it (P7), here one more. -/
theorem p69 (daring fear checkDaring checkFear : Nat) (equal : daring = fear)
    (p7d : checkDaring = daring + 1) (p7f : checkFear = fear + 1) :
    checkDaring = checkFear := by omega

/-- P70: the free man among the ignorant declines their favours where he can. -/
theorem p70 (accepts repaysTheirWay offends declines : Prop)
    (p37 : ¬ repaysTheirWay) (p42 : accepts → ¬ repaysTheirWay → offends)
    (avoid : (accepts → offends) → declines) : declines :=
  avoid fun a => p42 a p37

/-- P71: only free men are thoroughly grateful to one another. -/
theorem p71 {Man : Type} (free useful grateful : Man → Man → Prop)
    (p35 : ∀ a b, useful a b ↔ free a b) (def34 : ∀ a b, grateful a b ↔ useful a b) :
    ∀ a b, grateful a b ↔ free a b :=
  fun a b => (def34 a b).trans (p35 a b)

/-- P72: the free man never deceives: what reason told one it would tell all, and
then no common laws could be agreed. -/
theorem p72 {Man : Type} (deceives : Man → Prop) (lawsPossible : Prop)
    (universal : ∀ m, deceives m → ∀ n, deceives n) (absurd_ : (∀ n, deceives n) → ¬ lawsPossible)
    (laws : lawsPossible) : ∀ m, ¬ deceives m :=
  fun m h => absurd_ (universal m h) laws

/-- What reason would tell all is "break faith to escape death", and everyone
following that keeps faith in every other case. -/
theorem p72_narrow_rule :
    ∃ keeps : Bool → Bool → Prop, (∀ man, keeps man false) ∧ (∀ man, ¬ keeps man true) :=
  ⟨fun _ deathThreatens => deathThreatens = false, fun _ => rfl,
   fun _ h => Bool.noConfusion h⟩

/-- P73: one led by reason is freer in a state than alone. -/
theorem p73 (inState alone : Nat) (usefulOthers : Nat) (p37 : 0 < usefulOthers)
    (sum : inState = alone + usefulOthers) : alone < inState := by omega

end Spinoza.E4
