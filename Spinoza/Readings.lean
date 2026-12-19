import Spinoza.Basic

/-! Longer forms of demonstrations whose first theorem put a whole chain into one
hypothesis, or left part of the proposition out. Each hypothesis is something the
demonstration, a note to it, or an item it cites says, and is labelled so. -/

namespace Spinoza

/-- I, P1, with "prior" read as one-way dependence in conception. D3: a substance
is conceived through nothing else. D5: a mode is conceived through its substance. -/
theorem p1_prior (W : World) {s m : W.Thing} (hs : Substance W s)
    (hm : ModeOf W m s) : W.conceivedThrough m s ∧ ¬ W.conceivedThrough s m :=
  ⟨hm.2.2, fun h => hm.1 (hs.2.2.2 m h)⟩

namespace E1

/-- I, P17. "Nothing can exist outside himself" (P15), and what constrains from
outside is outside (D7). That God acts from the laws of his nature is P16. -/
theorem p17_text {T : Type} (inGod constrains : T → Prop) (acts byNature : Prop)
    (p15 : ∀ x, inGod x) (d7 : ∀ x, constrains x → ¬ inGod x)
    (p16 : acts → byNature) (h : acts) : byNature ∧ ¬ ∃ x, constrains x :=
  ⟨p16 h, fun ⟨x, c⟩ => d7 x c (p15 x)⟩

end E1

namespace E2

/-- II, P43. II, P20 gives the idea of the idea in God, referred to the mind in
the same way; II, P11, corollary, says what that is for the mind to have it, and
to be assured is to have it. -/
theorem p43_text {I : Type} (adequateInUs inGodViaMind assured : I → Prop)
    (ideaOf : I → I) (ii11c : ∀ i, adequateInUs i ↔ inGodViaMind i)
    (p20 : ∀ i, inGodViaMind i → inGodViaMind (ideaOf i))
    (certainty : ∀ i, adequateInUs (ideaOf i) → assured i)
    (i : I) (h : adequateInUs i) : adequateInUs (ideaOf i) ∧ assured i :=
  have k := (ii11c _).2 (p20 i ((ii11c i).1 h))
  ⟨k, certainty i k⟩

end E2

namespace E3

/-- III, P9, from III, P3 (the ideas that constitute the mind), P7, P8 and II,
P23. -/
theorem p9_text {I : Type} (constitutes strives indefinitely conscious : I → Prop)
    (p3 : ∀ i, constitutes i) (p7 : ∀ i, constitutes i → strives i)
    (p8 : ∀ i, strives i → indefinitely i) (ii23 : ∀ i, strives i → conscious i) :
    ∀ i, strives i ∧ indefinitely i ∧ conscious i :=
  fun i => have s := p7 i (p3 i); ⟨s, p8 i s, ii23 i s⟩

/-- III, P14. Affects had together are bodily affections had together (III, D3),
II, P18, recalls one image with the other, and II, P16, corollary 2, says the
image brings back the affect. -/
theorem p14_text {Affect Image : Type} (image : Affect → Image)
    (together : Affect → Affect → Prop) (seenTogether recalls : Image → Image → Prop)
    (brings : Affect → Affect → Prop)
    (d3 : ∀ a b, together a b → seenTogether (image a) (image b))
    (ii18 : ∀ x y, seenTogether x y → recalls x y)
    (ii16c2 : ∀ a b, recalls (image a) (image b) → brings a b)
    (symm : ∀ a b, together a b → together b a) {a b : Affect} (h : together a b) :
    brings a b ∧ brings b a :=
  have go : ∀ a b, together a b → brings a b :=
    fun a b h => ii16c2 a b (ii18 _ _ (d3 a b h))
  ⟨go a b h, go b a (symm a b h)⟩

/-- III, P16. The point of resemblance was there when the other object moved us
(hypothesis); perceiving it in this one brings it to mind; II, P18, brings the
affect with it; and what leads to an accidental cause is one too (III, P15). -/
theorem p16_text {T : Type} (brings : T → T → Prop) (has together : T → T → Prop)
    (moves affects : T → Prop) (perceived : ∀ x f, has x f → brings x f)
    (shared : ∀ o f, has o f → moves o → together f o)
    (ii18 : ∀ a b, together a b → brings a b) (p15 : ∀ a b, brings a b → moves b → affects a)
    (p15' : ∀ a b, brings a b → affects b → affects a)
    {x o f : T} (hx : has x f) (ho : has o f) (m : moves o) : affects x :=
  p15' x f (perceived x f hx) (p15 f o (ii18 f o (shared o f ho m)) m)

/-- III, P17: hatred from the pain (III, P13, note), love from the resemblance
(P16). -/
theorem p17_text {T : Type} (painsUs gladsByLikeness hates loves : T → Prop)
    (p13n : ∀ x, painsUs x → hates x) (p16 : ∀ x, gladsByLikeness x → loves x)
    {x : T} (pain : painsUs x) (like : gladsByLikeness x) : hates x ∧ loves x :=
  ⟨p13n x pain, p16 x like⟩

/-- III, P25, from III, P21, P12, P13 and II, P17. -/
theorem p25_text {C : Type} (gladsLoved saddensLoved gladsUs saddensUs affirms denies : C → Prop)
    (p21 : ∀ c, gladsLoved c → gladsUs c) (p21' : ∀ c, saddensLoved c → saddensUs c)
    (p12 : ∀ c, gladsUs c → affirms c) (p13 : ∀ c, saddensUs c → denies c) (c : C) :
    (gladsUs c ∨ gladsLoved c → affirms c) ∧ (saddensUs c ∨ saddensLoved c → denies c) :=
  ⟨fun h => h.elim (p12 c) (fun l => p12 c (p21 c l)),
   fun h => h.elim (p13 c) (fun l => p13 c (p21' c l))⟩

/-- III, P28, both halves. We strive to imagine what gladdens (III, P12), and
body keeps pace with mind (II, P7, corollary, and P11, corollary). The
destruction of what pains gladdens (III, P20), so we pursue that too. -/
theorem p28_text {T : Type} (gladdens strivesImagine pursues pains : T → Prop)
    (destruction : T → T) (p12 : ∀ x, gladdens x → strivesImagine x)
    (ii7c : ∀ x, strivesImagine x → pursues x) (p20 : ∀ x, pains x → gladdens (destruction x)) :
    (∀ x, gladdens x → pursues x) ∧ ∀ x, pains x → pursues (destruction x) :=
  have go : ∀ x, gladdens x → pursues x := fun x h => ii7c x (p12 x h)
  ⟨go, fun x h => go _ (p20 x h)⟩

/-- III, P32. III, P27: their delight makes us want the thing. Only one can have
it, so their having it hinders us, and we strive to remove what hinders
(III, P28). -/
theorem p32_text (theyHave weWant iHave hinders prevent : Prop)
    (p27 : theyHave → weWant) (onlyOne : ¬ (iHave ∧ theyHave))
    (hindrance : (theyHave → ¬ iHave) → theyHave → hinders)
    (p28 : weWant → hinders → prevent) (h : theyHave) : prevent :=
  p28 (p27 h) (hindrance (fun t i => onlyOne ⟨i, t⟩) h)

/-- III, P38. Endeavour grows with love (III, P28, P33), hatred thwarts it, the
thwarting pains in proportion (III, P11, note), and this pain comes "in addition
to the pain caused by hatred". -/
theorem p38_text (endeavour thwarted total : Nat → Nat) (hate : Nat)
    (p33 : ∀ a b, a < b → endeavour a < endeavour b)
    (p11 : ∀ a b, a < b → thwarted a < thwarted b)
    (added : ∀ love, total love = hate + thwarted (endeavour love))
    (never : thwarted (endeavour 0) = 0) {a b : Nat} (pos : 0 < a) (more : a < b) :
    total 0 < total a ∧ total a < total b := by
  have h₁ := p11 _ _ (p33 0 a pos)
  have h₂ := p11 _ _ (p33 a b more)
  rw [added 0, added a, added b]; omega

/-- III, P41, "proved in the same way" as P40: the pleasure is imitated, the
only cause conceived for it is the one who loves us, and pleasure with the idea
of its cause is love. -/
theorem p41_by_hypothesis {T : Type} (gladdened : Prop) (conceivedCause loves : T → Prop)
    (p27 : gladdened) (some_ : gladdened → ∃ c, conceivedCause c) {him : T}
    (only : ∀ c, conceivedCause c → c = him)
    (def6 : ∀ c, gladdened → conceivedCause c → loves c) : loves him :=
  let ⟨c, k⟩ := some_ p27
  only c k ▸ def6 c p27 k

/-- III, P45, with what III, P40 asks for: the one we love takes the hatred to be
undeserved. -/
theorem p45_text (hated noCause hatesBack pained wePained weHate : Prop)
    (p40 : hated → noCause → hatesBack) (p13 : hatesBack → pained)
    (p21 : pained → wePained) (def7 : wePained → weHate)
    (h : hated) (undeserved : noCause) : weHate :=
  def7 (p21 (p13 (p40 h undeserved)))

/-- Without it the demonstration's first step is not to be had: hatred taken to
be deserved need not be returned. -/
theorem p45_needs_no_cause :
    ∃ hated noCause hatesBack : Prop, (hated → noCause → hatesBack) ∧ hated ∧ ¬ hatesBack :=
  ⟨True, False, False, fun _ h => h, trivial, id⟩

/-- III, P47, by the second proof in the note. What we hate pains us (III, P13,
note); to rejoice at its harm is to think of it; and to remember a thing is to
regard it as present (II, P17, corollary), so the pain comes back with it. -/
theorem p47_by_note {T : Type} (hated rejoiceAtHarm remembered present pain : T → Prop)
    (p13 : ∀ x, hated x → present x → pain x) (thought : ∀ x, rejoiceAtHarm x → remembered x)
    (ii17c : ∀ x, remembered x → present x) {x : T} (h : hated x) (j : rejoiceAtHarm x) :
    rejoiceAtHarm x ∧ pain x :=
  ⟨j, p13 x h (ii17c x (thought x j))⟩

/-- III, P52. The mind passes on only to what it recalls (III, P52,
demonstration), and recalls only what it has seen with the thing (II, P18). -/
theorem p52_text {T : Type} (seenWith recalls : T → T → Prop) (passesOn : T → Prop)
    (ii18 : ∀ x y, seenWith x y → recalls x y) (converse : ∀ x y, recalls x y → seenWith x y)
    (moves : ∀ x y, recalls x y → passesOn x) (only : ∀ x, passesOn x → ∃ y, recalls x y)
    {common singular other : T} (c : seenWith common other) (s : ∀ y, ¬ seenWith singular y) :
    passesOn common ∧ ¬ passesOn singular :=
  ⟨moves _ _ (ii18 _ _ c), fun h => let ⟨y, r⟩ := only _ h; s y (converse _ y r)⟩

/-- III, P58: some ideas are adequate (II, P40, note), the mind then regards
itself (II, P43) and so is gladdened (III, P53); it strives through them (III,
P9), and striving is desire. -/
theorem p58_text {Idea : Type} (adequate regardsSelf glad strives desires : Idea → Prop)
    (some_ : ∃ i, adequate i) (ii43 : ∀ i, adequate i → regardsSelf i)
    (p53 : ∀ i, regardsSelf i → glad i) (p9 : ∀ i, strives i) (note : ∀ i, strives i → desires i) :
    (∃ i, adequate i ∧ glad i) ∧ ∃ i, adequate i ∧ desires i :=
  let ⟨i, a⟩ := some_
  ⟨⟨i, a, p53 i (ii43 i a)⟩, i, a, note i (p9 i)⟩

end E3

namespace E4

/-- IV, P6, read as: some passion can. Its force is that of the external cause
(IV, P5), which may exceed any of ours (IV, P3), and what exceeds our power we
cannot remove. -/
theorem p6_text (own : Nat) (force cause : Nat → Nat) (removes : Nat → Prop)
    (p5 : ∀ x, force x = cause x) (p3 : ∀ n, ∃ x, n < cause x)
    (need : ∀ x, removes x → force x ≤ own) : ∃ x, own < force x ∧ ¬ removes x :=
  let ⟨x, h⟩ := p3 own
  have k : own < force x := p5 x ▸ h
  ⟨x, k, fun r => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le k (need x r))⟩

/-- IV, P14. To check an emotion by being true would be to remove something
positive in it by the presence of truth, which IV, P1, rules out. As an emotion,
it checks by strength (IV, P7). -/
theorem p14_text {E : Type} (byTruth removesPositive asAffect checks : E → Prop)
    (positive : ∀ e, byTruth e → removesPositive e) (p1 : ∀ e, ¬ removesPositive e)
    (two : ∀ e, checks e → byTruth e ∨ asAffect e) :
    ∀ e, ¬ byTruth e ∧ (checks e → asAffect e) :=
  fun e => have n : ¬ byTruth e := fun t => p1 e (positive e t)
  ⟨n, fun c => (two e c).resolve_left n⟩

/-- IV, P29. One thing determines another only under an attribute they share (I,
P28; II, P6), and good and bad are what affect our power (IV, P8). -/
theorem p29_text {T A : Type} (has : T → A → Prop) (affects : T → T → Prop)
    (good bad : T → Prop) (man : T)
    (ii6 : ∀ x y, affects x y → ∃ a, has x a ∧ has y a) (p8 : ∀ x, good x ∨ bad x → affects x man)
    {x : T} (h : ¬ ∃ a, has x a ∧ has man a) : ¬ affects x man ∧ ¬ good x ∧ ¬ bad x :=
  have n : ¬ affects x man := fun a => h (ii6 x man a)
  ⟨n, fun g => n (p8 x (Or.inl g)), fun b => n (p8 x (Or.inr b))⟩

/-- IV, P30. Bad is what lessens our power (IV, P8). Through what it shares with
us it would lessen the same in itself, against III, P4; and what lessens ours is
contrary to us (III, P5). -/
theorem p30_text {Q : Type} (shared bad lessensUs lessensItself contrary : Q → Prop)
    (p8 : ∀ q, bad q → lessensUs q) (same : ∀ q, shared q → lessensUs q → lessensItself q)
    (p4 : ∀ q, ¬ lessensItself q) (p5 : ∀ q, lessensUs q → contrary q) :
    ∀ q, bad q → ¬ shared q ∧ contrary q :=
  fun q b => ⟨fun s => p4 q (same q s (p8 q b)), p5 q (p8 q b)⟩

/-- IV, P37, second clause. The mind's essence is knowledge, which involves
knowledge of God (II, P11, P47); desire is that essence (III, definition 1 of the
emotions); so the desire grows with the knowledge. -/
theorem p37_more {G : Type} (wantsSelf wantsOthers : G → Prop) (essence desire : Nat → Nat)
    (p35 : ∀ g, wantsSelf g → wantsOthers g)
    (ii47 : ∀ a b, a < b → essence a < essence b) (def1 : ∀ k, desire k = essence k) :
    (∀ g, wantsSelf g → wantsOthers g) ∧ ∀ a b, a < b → desire a < desire b :=
  ⟨p35, fun a b h => by rw [def1, def1]; exact ii47 a b h⟩

/-- IV, P42. Mirth keeps the parts in proportion (III, P11, note) and excess is
one part outdoing the rest (IV, P43), so mirth has none; it is good (IV, P39),
and melancholy bad (IV, P38). -/
theorem p42_text {E : Type} (mirth melancholy proportioned excessive lessens good bad : E → Prop)
    (equal : ∀ e, mirth e → proportioned e) (p43 : ∀ e, excessive e → ¬ proportioned e)
    (p39 : ∀ e, proportioned e → good e) (down : ∀ e, melancholy e → lessens e)
    (p38 : ∀ e, lessens e → bad e) :
    (∀ e, mirth e → ¬ excessive e ∧ good e) ∧ ∀ e, melancholy e → bad e :=
  ⟨fun e m => ⟨fun x => p43 e x (equal e m), p39 e (equal e m)⟩, fun e m => p38 e (down e m)⟩

/-- IV, P43. A passion may exceed our other powers (IV, P6); if local it then
hinders the body, which is bad (IV, P38); and pain comes in every degree (IV,
P3, P5), so one can be great enough to hold it back. -/
theorem p43_text (rest : Nat) (hinders bad : Nat → Prop) (pain : Nat → Nat)
    (p6 : ∃ t, rest < t) (local_ : ∀ t, rest < t → hinders t) (p38 : ∀ t, hinders t → bad t)
    (p3 : ∀ n, ∃ g, n ≤ pain g) :
    ∃ t, rest < t ∧ bad t ∧ ∃ g, t - pain g ≤ rest :=
  let ⟨t, h⟩ := p6
  let ⟨g, k⟩ := p3 t
  ⟨t, h, p38 t (local_ t h), g, by omega⟩

/-- IV, P44: love as stimulation with the idea of a cause (III, P11, note), and
desire as strong as its emotion (III, P37). -/
theorem p44_text (rest : Nat) (love desire : Nat → Nat)
    (p43 : ∃ t, rest < t) (def6 : ∀ t, love t = t) (p37 : ∀ t, love t ≤ desire t) :
    (∃ t, rest < love t) ∧ ∃ t, rest < desire t :=
  let ⟨t, h⟩ := p43
  have k : rest < love t := (def6 t).symm ▸ h
  ⟨⟨t, k⟩, t, Nat.lt_of_lt_of_le k (p37 t)⟩

/-- IV, P56. Who does not know himself does not know the foundation of virtue
(IV, P22, corollary); who acts by reason knows that he does (II, P43); and to
act from virtue is to act by reason (IV, P24). -/
theorem p56_text (selfKnowledge foundation reason virtue : Nat → Nat)
    (p22c : ∀ m, foundation m ≤ selfKnowledge m) (ii43 : ∀ m, reason m ≤ foundation m)
    (p24 : ∀ m, virtue m = reason m) {m : Nat} (extreme : selfKnowledge m = 0) :
    ∀ n, virtue m ≤ virtue n := by
  intro n
  have := p22c m; have := ii43 m; have := p24 m; omega

end E4

namespace E5

/-- V, P15: self-knowledge gladdens in proportion (III, P53), with the idea of
God (V, P14), and that is love (III, definition 6 of the emotions). -/
theorem p15_text (joy love : Nat → Nat) (withGod : Nat → Prop)
    (p53 : ∀ a b, a < b → joy a < joy b) (p14 : ∀ a, withGod a)
    (def6 : ∀ a, withGod a → love a = joy a) :
    ∀ a b, a < b → love a < love b :=
  fun a b h => by rw [def6 a (p14 a), def6 b (p14 b)]; exact p53 a b h

/-- V, P17. God's ideas are adequate (II, P32), so he has no passion; he passes
to no greater or less perfection (I, P20, corollary 2), and pleasure and pain are
such passages (definitions 2 and 3). -/
theorem p17_text {M : Type} (passion fromInadequate up down joy pain : M → Prop)
    (def_ : ∀ m, passion m → fromInadequate m) (ii32 : ∀ m, ¬ fromInadequate m)
    (i20c : ∀ m, ¬ up m ∧ ¬ down m) (def2 : ∀ m, joy m → up m) (def3 : ∀ m, pain m → down m) :
    ∀ m, ¬ passion m ∧ ¬ joy m ∧ ¬ pain m :=
  fun m => ⟨fun p => ii32 m (def_ m p), fun j => (i20c m).1 (def2 m j),
    fun p => (i20c m).2 (def3 m p)⟩

/-- V, P21. To imagine a body as existing is for one's own body to be affected
(II, P26), which the mind expresses only while the body lasts (II, P8,
corollary); memory is a linking of such images (II, P18, note). -/
theorem p21_text {Time : Type} (imagines remembers affirmsBody bodyLasts : Time → Prop)
    (ii26 : ∀ t, imagines t → affirmsBody t) (ii8c : ∀ t, affirmsBody t → bodyLasts t)
    (ii18n : ∀ t, remembers t → imagines t) (t : Time) (gone : ¬ bodyLasts t) :
    ¬ imagines t ∧ ¬ remembers t :=
  have n : ¬ imagines t := fun i => gone (ii8c t (ii26 t i))
  ⟨n, fun r => n (ii18n t r)⟩

end E5

end Spinoza
