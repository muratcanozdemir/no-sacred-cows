import Spinoza.Affects

/-! Part III, propositions 14 to 59. Checked against the Elwes translation.

One theorem per proposition, named after it. Hypotheses are what the
demonstration cites, plus whatever else it was found to need. Many are short:
the demonstrations are short chains. -/

namespace Spinoza.E3

/-! ### P14-P18: association -/

section Association
variable {A : Type} (together recalls : A → A → Prop)

/-- P14, from II, P18: what has affected us together is recalled together. -/
theorem p14 (ii18 : ∀ a b, together a b → recalls a b)
    (symm : ∀ a b, together a b → together b a) {a b : A} (h : together a b) :
    recalls a b ∧ recalls b a :=
  ⟨ii18 _ _ h, ii18 _ _ (symm _ _ h)⟩

/-- x is a cause of joy by itself or by what it recalls. -/
def Gladdens (joy : A → Prop) (x : A) : Prop := joy x ∨ ∃ y, recalls x y ∧ joy y

/-- P15: anything can be accidentally a cause of joy (the same for pain and
desire), namely by having been there together with a cause of it. -/
theorem p15 (ii18 : ∀ a b, together a b → recalls a b) (joy : A → Prop)
    {x y : A} (h : together x y) (hy : joy y) : Gladdens recalls joy x :=
  Or.inr ⟨y, ii18 _ _ h, hy⟩

/-- P16: resemblance suffices. The shared feature was there when the other
object gave joy. -/
theorem p16 (ii18 : ∀ a b, together a b → recalls a b) (joy : A → Prop)
    (has : A → A → Prop) (present : ∀ o f, has o f → joy o → together f o)
    (carries : ∀ o f, has o f → Gladdens recalls joy f → Gladdens recalls joy o)
    {x o f : A} (hx : has x f) (ho : has o f) (j : joy o) :
    Gladdens recalls joy x :=
  carries x f hx (p15 together recalls ii18 joy (present o f ho j) j)

end Association

/-- P17: we love and hate the same thing at once. -/
theorem p17 {T : Type} (loves hates resembles : T → T → Prop) {me x liked : T}
    (painful : hates me x) (p16 : resembles x liked → loves me x)
    (r : resembles x liked) : loves me x ∧ hates me x :=
  ⟨p16 r, painful⟩

/-- P17 needs love and hate to be able to share a subject: read as contraries in
the sense of P5, its premises cannot all hold. Spinoza's note answers that the
body has many parts, affected in different ways, and IV, D5 allows contraries
"not by nature, but by accident". -/
theorem p17_against_p5 {T : Type} (loves hates resembles : T → T → Prop)
    {me x liked : T} (p5 : ¬ (loves me x ∧ hates me x)) (painful : hates me x)
    (p16 : resembles x liked → loves me x) : ¬ resembles x liked :=
  fun r => p5 (p17 loves hates resembles painful p16 r)

/-- P18: past and future images move us as present ones do: the body's
disposition is the same whatever the tense (II, P16 corollary 2), and the affect
goes with the disposition. -/
theorem p18 {Image Tense Disposition Affect : Type}
    (disposition : Image → Tense → Disposition) (affect : Disposition → Affect)
    (ii16c : ∀ i s t, disposition i s = disposition i t) (i : Image)
    (past present : Tense) :
    affect (disposition i past) = affect (disposition i present) :=
  congrArg affect (ii16c i past present)

/-! ### P19-P26: what befalls those we love and hate -/

section Sympathy
variable {T : Type} (loves hates : T → T → Prop)
  (conceivesDestroyed conceivesKept joy pain : T → T → Prop)

/-- P19: the lover strives to affirm the object (P12); what excludes it checks
that striving (II, P17), and a check is pain. -/
theorem p19
    (lost : ∀ m x, loves m x → conceivesDestroyed m x → pain m x)
    (kept : ∀ m x, loves m x → conceivesKept m x → joy m x)
    {m x : T} (h : loves m x) :
    (conceivesDestroyed m x → pain m x) ∧ (conceivesKept m x → joy m x) :=
  ⟨lost m x h, kept m x h⟩

/-- P20: whoever conceives what they hate destroyed is glad: they strive to
conceive what excludes it (P13), and what helps a striving gladdens (P11 note). -/
theorem p20 (conceivesDestroyed conceivesExcluder strives : T → T → Prop)
    (excluder : ∀ m x, conceivesDestroyed m x → conceivesExcluder m x)
    (p13 : ∀ m x, hates m x → strives m x)
    (p11 : ∀ m x, strives m x → conceivesExcluder m x → joy m x)
    {m x : T} (h : hates m x) (d : conceivesDestroyed m x) : joy m x :=
  p11 m x (p13 m x h) (excluder m x d)

end Sympathy

/-- P21: the lover's joy rises with the beloved's: greater joy posits its subject
more strongly (P11 note), and what posits the beloved's existence more helps the
lover's striving more (P19). -/
theorem p21 (posited help : Nat → Nat)
    (p11 : ∀ a b, a ≤ b → posited a ≤ posited b)
    (p19 : ∀ a b, a ≤ b → help a ≤ help b) {a b : Nat} (h : a ≤ b) :
    help (posited a) ≤ help (posited b) :=
  p19 _ _ (p11 a b h)

/-- That premise is needed: an image can affirm that the beloved exists equally
well whatever the beloved feels. -/
theorem p21_needs_degree :
    ∃ help : Nat → Nat, (∀ felt, 0 < help felt) ∧ ¬ ∀ a b, a < b → help a < help b :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, fun h => Nat.lt_irrefl 1 (h 0 1 Nat.one_pos)⟩

section Third
variable {T : Type} (loves hates imaginesGladdens imaginesGrieves joy pain : T → T → Prop)

/-- P22: we love whoever gladdens what we love, and hate whoever grieves it. -/
theorem p22
    (p21 : ∀ m x y, loves m x → imaginesGladdens m y → imaginesGladdens y x → joy m y)
    (love_def : ∀ m y, joy m y → loves m y)
    {m x y : T} (h : loves m x) (seen : imaginesGladdens m y)
    (g : imaginesGladdens y x) : loves m y :=
  love_def m y (p21 m x y h seen g)

/-- P23: a hated thing's pain gladdens, its joy pains. Pain is read as partial
destruction, so that P20 applies. -/
theorem p23 (conceivesDestroyed conceivesPained : T → T → Prop)
    (partly : ∀ m x, conceivesPained m x → conceivesDestroyed m x)
    (p20 : ∀ m x, hates m x → conceivesDestroyed m x → joy m x)
    {m x : T} (h : hates m x) (s : conceivesPained m x) : joy m x :=
  p20 m x h (partly m x s)

/-- P24: we hate whoever gladdens what we hate. -/
theorem p24
    (p23 : ∀ m x y, hates m x → imaginesGladdens y x → pain m y)
    (hate_def : ∀ m y, pain m y → hates m y)
    {m x y : T} (h : hates m x) (g : imaginesGladdens y x) : hates m y :=
  hate_def m y (p23 m x y h g)

end Third

section Affirming
variable {Claim : Type} (gladdens saddens affirms denies : Claim → Prop)

/-- P25: we try to affirm of ourselves and the loved what we think will gladden,
and to deny what we think will pain. -/
theorem p25 (p12 : ∀ c, gladdens c → affirms c) (p13 : ∀ c, saddens c → denies c)
    (c : Claim) : (gladdens c → affirms c) ∧ (saddens c → denies c) :=
  ⟨p12 c, p13 c⟩

/-- P26: of the hated, the reverse. -/
theorem p26 (hurtsThem pleasesThem : Claim → Prop)
    (p23g : ∀ c, hurtsThem c → gladdens c) (p23s : ∀ c, pleasesThem c → saddens c)
    (p12 : ∀ c, gladdens c → affirms c) (p13 : ∀ c, saddens c → denies c)
    (c : Claim) : (hurtsThem c → affirms c) ∧ (pleasesThem c → denies c) :=
  ⟨fun h => p12 c (p23g c h), fun h => p13 c (p23s c h)⟩

end Affirming

/-! ### P27: imitation -/

/-- `conceives m y e`: m conceives y affected with e. `feels m e`. -/
structure Minds where
  Being : Type
  Affect : Type
  similar : Being → Being → Prop
  conceives : Being → Being → Affect → Prop
  feels : Being → Affect → Prop

/-- What the demonstration asserts: to represent a like body's modification is
to have a like one. -/
def Imitation (M : Minds) : Prop :=
  ∀ m y e, M.similar m y → M.conceives m y e → M.feels m e

theorem p27 (M : Minds) (im : Imitation M) {m y : M.Being} {e : M.Affect}
    (s : M.similar m y) (c : M.conceives m y e) : M.feels m e :=
  im m y e s c

/-- Representing an affect is not thereby having it, without that premise. -/
theorem p27_needs_imitation : ∃ M : Minds, ¬ Imitation M :=
  ⟨⟨Unit, Unit, fun _ _ => True, fun _ _ _ => True, fun _ _ => False⟩,
   fun h => h () () () trivial trivial⟩

/-- P27 corollary I: we love whoever gladdens one like us. -/
theorem p27c1 {T : Type} (gladdensALike joyFrom loves : T → T → Prop)
    (p27 : ∀ m y, gladdensALike m y → joyFrom m y)
    (love_def : ∀ m y, joyFrom m y → loves m y) {m y : T}
    (h : gladdensALike m y) : loves m y :=
  love_def m y (p27 m y h)

/-- P27 corollary II: we cannot hate what we pity, if hating it would mean being
glad of its misery and the two affects exclude each other. P17 lets contraries
share a subject, so the second premise is not free. -/
theorem p27c2 (pity hate glad pained : Prop) (p : pity → pained)
    (h : hate → glad) (excl : ¬ (glad ∧ pained)) (hp : pity) : ¬ hate :=
  fun hh => excl ⟨h hh, p hp⟩

/-- P27 corollary III: we try to free from misery what we pity. -/
theorem p27c3 {T : Type} (pities pained seeksRelief : T → T → Prop)
    (p27 : ∀ m x, pities m x → pained m x)
    (p13 : ∀ m x, pained m x → seeksRelief m x) {m x : T} (h : pities m x) :
    seeksRelief m x :=
  p13 m x (p27 m x h)

/-! ### P28-P32: what we try to bring about -/

/-- P28: we try to bring about what we think leads to joy. The step from
imagining a thing to acting for it is taken from the equality of the mind's
endeavour with the body's (II, P7 and P11 corollaries). -/
theorem p28 {Thing : Type} (gladdens imagines pursues : Thing → Prop)
    (p12 : ∀ x, gladdens x → imagines x)
    (acts : ∀ x, imagines x → pursues x) {x : Thing} (h : gladdens x) :
    pursues x :=
  acts x (p12 x h)

theorem p28_needs_action :
    ∃ (gladdens imagines pursues : Unit → Prop),
      (∀ x, gladdens x → imagines x) ∧ gladdens () ∧ ¬ pursues () :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ _ => trivial, trivial, id⟩

/-- P29: we try to do what we think others like. -/
theorem p29 {Deed : Type} (othersLike gladdens pursues : Deed → Prop)
    (p27 : ∀ d, othersLike d → gladdens d) (p28 : ∀ d, gladdens d → pursues d)
    {d : Deed} (h : othersLike d) : pursues d :=
  p28 d (p27 d h)

/-- P30: whoever thinks to have gladdened others is glad, with the idea of
himself as cause. -/
theorem p30 {T : Type} (gladdenedOthers glad selfAsCause : T → Prop)
    (p27 : ∀ m, gladdenedOthers m → glad m)
    (conscious : ∀ m, gladdenedOthers m → selfAsCause m)
    {m : T} (h : gladdenedOthers m) : glad m ∧ selfAsCause m :=
  ⟨p27 m h, conscious m h⟩

/-- P31: love is strengthened by another's love, if the imitated affect adds to
the one already there. -/
theorem p31 (mine imitated total : Nat) (adds : total = mine + imitated)
    (some_ : 0 < imitated) : mine < total := by omega

/-- And if the two do not add, but the stronger simply prevails, it need not
be. -/
theorem p31_needs_addition : ¬ ∀ mine imitated, 0 < imitated → mine < max mine imitated :=
  fun h => Nat.lt_irrefl 2 (h 2 1 Nat.one_pos)

/-- P31 corollary: we try to make others love what we love. -/
theorem p31c {T : Type} (iLove gladdensIfShared pursues : T → Prop)
    (p31 : ∀ x, iLove x → gladdensIfShared x)
    (p28 : ∀ x, gladdensIfShared x → pursues x) {x : T} (h : iLove x) : pursues x :=
  p28 x (p31 x h)

/-- P32: where only one can have it, we try to keep the other from it. -/
theorem p32 (iHave theyHave : Prop) (want pursuesKeeping : Prop)
    (p27 : theyHave → want) (only_one : ¬ (iHave ∧ theyHave))
    (p28 : want → ¬ (iHave ∧ theyHave) → pursuesKeeping) (h : theyHave) :
    pursuesKeeping :=
  p28 (p27 h) only_one

/-! ### P33-P39: love returned, jealousy, injury -/

/-- P33: we try to make the like thing we love love us. -/
theorem p33 {T : Type} (loves similar pursuesLoveFrom pursuesGladdening : T → T → Prop)
    (p29 : ∀ m x, loves m x → similar m x → pursuesGladdening m x)
    (as_cause : ∀ m x, pursuesGladdening m x → pursuesLoveFrom m x)
    {m x : T} (h : loves m x) (s : similar m x) : pursuesLoveFrom m x :=
  as_cause m x (p29 m x h s)

/-- P34: the more the beloved is affected towards us, the more our pleasure in
ourselves: our striving to be loved (P33) is the more assisted, and assistance is
pleasure (P11 note). -/
theorem p34 (assisted selfJoy : Nat → Nat)
    (p33 : ∀ a b, a < b → assisted a < assisted b)
    (p11 : ∀ a b, assisted a < assisted b → selfJoy a < selfJoy b)
    {a b : Nat} (h : a < b) : selfJoy a < selfJoy b :=
  p11 a b (p33 a b h)

/-- P35: jealousy. The striving to be closest is checked by the image of the
beloved with a rival. -/
theorem p35 (strives checked pain hatesBeloved enviesRival : Prop)
    (p34 : strives) (rival : strives → checked) (p11 : checked → pain)
    (toBeloved : pain → hatesBeloved) (toRival : pain → enviesRival) :
    hatesBeloved ∧ enviesRival :=
  have p := p11 (rival p34)
  ⟨toBeloved p, toRival p⟩

/-- P36: we want a thing under the circumstances we first enjoyed it in, each of
them having become a cause of joy by P15. -/
theorem p36 {C : Type} (attended gladdens wanted : C → Prop)
    (p15 : ∀ c, attended c → gladdens c) (p28 : ∀ c, gladdens c → wanted c) :
    ∀ c, attended c → wanted c :=
  fun c h => p28 c (p15 c h)

/-- P36 corollary: missing one pains: to miss it is to conceive what excludes it,
and that pains a lover (P19). -/
theorem p36c {C : Type} (wanted missing conceivedExcluded pains : C → Prop)
    (excludes : ∀ c, missing c → conceivedExcluded c)
    (p19 : ∀ c, wanted c → conceivedExcluded c → pains c) {c : C} (w : wanted c)
    (m : missing c) : pains c :=
  p19 c w (excludes c m)

/-- P37: desire is as great as the affect it comes from, if the power spent in
removing a pain or keeping a joy equals the power it touches. IV, P18 denies
that for equal joy and pain: see `E4.p18_against_p37`. -/
theorem p37 (desire : Nat → Nat) (equals : ∀ a, desire a = a) {a b : Nat}
    (h : a < b) : desire a < desire b := by rw [equals, equals]; exact h

/-- P38: hatred of what was loved exceeds hatred from the same cause alone, by
the thwarted strivings of the former love. -/
theorem p38 (hate formerLove thwarted : Nat)
    (p13 : 0 < formerLove → 0 < thwarted) (h : 0 < formerLove) :
    hate < hate + thwarted := by have := p13 h; omega

/-- P39: the hater injures unless fearing a greater evil, the stronger desire
prevailing (P37). -/
theorem p39 (injure fear : Nat) (acts : Prop) [Decidable acts]
    (prevails : acts ↔ fear ≤ injure) : acts ↔ ¬ injure < fear := by
  rw [prevails]; omega

/-! ### P40-P45: returned hatred and love -/

/-- P40. The demonstration imitates the other's hatred (P27) and gets hatred of
the other. -/
theorem p40 {T : Type} (thinksHatedBy pained hates : T → T → Prop)
    (p27 : ∀ m y, thinksHatedBy m y → pained m y)
    (hate_def : ∀ m y, pained m y → hates m y) {m y : T}
    (h : thinksHatedBy m y) : hates m y :=
  hate_def m y (p27 m y h)

/-- Copying his hatred together with its object would give hatred of me. The
demonstration does not do that: it copies the pain, and supplies the object from
the hypothesis (see `p40_by_hypothesis`). This countermodel only shows that the
hypothesis is doing work. -/
theorem p40_imitation_keeps_object :
    ∃ (hates : Bool → Bool → Prop) (me him : Bool),
      hates him me ∧ hates me me ∧ ¬ hates me him :=
  ⟨fun _ object => object = false, false, true, rfl, rfl,
   fun h => Bool.noConfusion h⟩

/-- P40 as the demonstration has it: the pain is imitated, I conceive no cause
of it but him, and pain with the idea of a cause is hatred of that cause. -/
theorem p40_by_hypothesis {T : Type} (pained : Prop) (conceivedCause hates : T → Prop)
    (p27 : pained) (some_ : pained → ∃ c, conceivedCause c) {him : T}
    (only : ∀ c, conceivedCause c → c = him)
    (def7 : ∀ c, pained → conceivedCause c → hates c) : hates him :=
  let ⟨c, h⟩ := some_ p27
  only c h ▸ def7 c p27 h

/-- P40 corollaries I and II: hatred joined to love wavers; thought to have been
injured from hatred, we repay. -/
theorem p40c (loves hates : Prop) (p40 : hates) (l : loves) : loves ∧ hates :=
  ⟨l, p40⟩

theorem p40c2 (hatesBack recallsInjury repays : Prop) (p40 : hatesBack)
    (p26 : hatesBack → recallsInjury) (p39 : recallsInjury → repays) : repays :=
  p39 (p26 p40)

/-- P41: thought to be loved without cause, we love back. -/
theorem p41 {T : Type} (thinksLovedBy gladdened loves : T → T → Prop)
    (p27 : ∀ m y, thinksLovedBy m y → gladdened m y)
    (love_def : ∀ m y, gladdened m y → loves m y) {m y : T}
    (h : thinksLovedBy m y) : loves m y :=
  love_def m y (p27 m y h)

theorem p41c (loves hates : Prop) (p41 : loves) (h : hates) : loves ∧ hates :=
  ⟨p41, h⟩

/-- P42: a benefit given from love or hope of honour and met without gratitude
pains: the giver seeks love in return (P33), and seeing none conceives what
excludes it, which pains (P19). -/
theorem p42 (benefits hopesLove seesNone conceivesExcluded pain : Prop)
    (p33 : benefits → hopesLove) (excludes : seesNone → conceivesExcluded)
    (p19 : hopesLove → conceivesExcluded → pain)
    (b : benefits) (h : seesNone) : pain :=
  p19 (p33 b) (excludes h)

/-- P43: returned hatred increases hatred; love can destroy it, if stronger. -/
theorem p43 (hate new_ love : Nat) (h : 0 < new_) :
    hate < hate + new_ ∧ (hate ≤ love → hate - love = 0) := by
  constructor <;> omega

/-- P44: love that has overcome hatred is greater, by the joy of being rid of the
pain. -/
theorem p44 (love relief : Nat) (p37 : 0 < relief) : love < love + relief := by omega

/-- P45: we hate the like one who hates the like one we love. -/
theorem p45 (beloved_pained pained hates : Prop) (p40 : beloved_pained)
    (p21 : beloved_pained → pained) (hate_def : pained → hates) : hates :=
  hate_def (p21 p40)

/-! ### P46-P52 -/

/-- P46: from one of a class to the class, by resemblance (P16). -/
theorem p46 {T : Type} (inClass lovesIt : T → Prop) (stranger : T)
    (p16 : ∀ x, inClass x → inClass stranger → lovesIt stranger → lovesIt x)
    (h : inClass stranger) (l : lovesIt stranger) : ∀ x, inClass x → lovesIt x :=
  fun x hx => p16 x hx h l

/-- P47: joy at a hated thing's harm is mixed with pain, by imitation. -/
theorem p47 (M : Minds) (im : Imitation M) {m y : M.Being} {sorrow gladness : M.Affect}
    (s : M.similar m y) (c : M.conceives m y sorrow) (glad : M.feels m gladness) :
    M.feels m gladness ∧ M.feels m sorrow :=
  ⟨glad, im m y sorrow s c⟩

/-- P27 covers only what is like us, and P47 is stated of anything hated. So the
first demonstration needs likeness. The note gives a second that does not (see
`p47_by_memory`). -/
theorem p47_needs_likeness :
    ∃ (M : Minds) (m y : M.Being) (sorrow : M.Affect),
      Imitation M ∧ M.conceives m y sorrow ∧ ¬ M.feels m sorrow :=
  ⟨⟨Unit, Unit, fun _ _ => False, fun _ _ _ => True, fun _ _ => False⟩,
   (), (), (), fun _ _ _ h => h.elim, trivial, id⟩

/-- P47, second proof (note): a remembered thing is regarded as present, so the
pain it used to give returns, checked but not destroyed. -/
theorem p47_by_memory (joy pain : Nat) (returns : 0 < pain) (checked : joy < pain + joy) :
    0 < pain ∧ joy < joy + pain := by omega

/-- P48: love of Peter is the joy laid to Peter; lay part elsewhere and it is
less, lay all elsewhere and it is gone. -/
theorem p48 (joy others : Nat) (h : others ≤ joy) :
    joy - others ≤ joy ∧ (others = joy → joy - others = 0) := by
  constructor <;> omega

/-- P49: a thing thought free gets the whole affect; one thought necessary shares
it with its causes. -/
theorem p49 (whole share : Nat) (others : 0 < whole - share) : share < whole := by
  omega

/-- P50: anything can be accidentally a cause of hope or fear (P15). -/
theorem p50 {A : Type} (together recalls : A → A → Prop)
    (ii18 : ∀ a b, together a b → recalls a b) (hoped : A → Prop) {x y : A}
    (h : together x y) (hy : hoped y) : Gladdens recalls hoped x :=
  p15 together recalls ii18 hoped h hy

/-- P51: the same object may affect two men differently, if the affect depends on
the one affected. -/
theorem p51 : ∃ affect : Bool → Unit → Bool, affect false () ≠ affect true () :=
  ⟨fun man _ => man, Bool.noConfusion⟩

/-- P52: what recalls nothing else holds the mind longer. -/
theorem p52 {T : Type} (recalls : T → T → Prop) (leaves : T → Prop)
    (only_by : ∀ x, leaves x → ∃ y, recalls x y) {x : T}
    (singular : ∀ y, ¬ recalls x y) : ¬ leaves x :=
  fun h => let ⟨y, r⟩ := only_by x h; singular y r

/-! ### P53-P59: self-regard, kinds of affect, active affects -/

/-- P53: contemplating its power the mind is glad, the more the more distinctly:
such contemplation is taken to be a passage to greater perfection, which is joy
(P11 note). -/
theorem p53 (perfection joy : Nat → Nat)
    (passage : ∀ a b, a < b → perfection a < perfection b)
    (p11 : ∀ a b, perfection a < perfection b → joy a < joy b)
    {a b : Nat} (h : a < b) : joy a < joy b :=
  p11 a b (passage a b h)

/-- P54: the mind strives to conceive only what affirms its power, its essence
affirming only that. -/
theorem p54 {C : Type} (strives fromEssence affirmsPower : C → Prop)
    (p7 : ∀ c, strives c → fromEssence c)
    (affirms : ∀ c, fromEssence c → affirmsPower c) :
    ∀ c, strives c → affirmsPower c :=
  fun c h => affirms c (p7 c h)

/-- P55: contemplating its weakness, the mind is pained, its striving being
checked. -/
theorem p55 (weakness checked pain : Prop) (p54 : weakness → checked)
    (p11 : checked → pain) (h : weakness) : pain :=
  p11 (p54 h)

/-- P55 corollary: none envies virtue but in an equal, desiring only what could
follow from his own nature. -/
theorem p55c {Man Virtue : Type} (nature : Man → Virtue → Prop)
    (desires : Man → Virtue → Prop) (envies : Man → Man → Prop)
    (own : ∀ m v, desires m v → nature m v)
    (envy : ∀ m n, envies m n → ∃ v, desires m v ∧ nature n v)
    {m n : Man} (unlike : ∀ v, nature n v → ¬ nature m v) : ¬ envies m n :=
  fun h => let ⟨v, d, nv⟩ := envy m n h; unlike v nv (own m v d)

/-- P56: as many kinds of affect as of objects, if an affect's nature involves its
object's. -/
theorem p56 {Object Kind : Type} (affect : Object → Kind)
    (involves : ∀ a b, affect a = affect b → a = b) {a b : Object} (h : a ≠ b) :
    affect a ≠ affect b :=
  fun e => h (involves a b e)

/-- P57: affects of two individuals differ only as their essences differ, if the
object is held fixed. -/
theorem p57 {Essence Object Affect : Type} (affect : Essence → Object → Affect)
    (o : Object) {x y : Essence} (h : affect x o ≠ affect y o) : x ≠ y :=
  fun e => h (e ▸ rfl)

/-- Without holding it fixed, one essence has different affects (P56). -/
theorem p57_needs_same_object :
    ∃ affect : Unit → Bool → Bool, affect () false ≠ affect () true :=
  ⟨fun _ o => o, Bool.noConfusion⟩

/-- P58: there are active joys and desires, since the mind has some adequate
ideas and is glad in contemplating itself through them. -/
theorem p58 {Idea : Type} (adequate gladThrough desiresThrough : Idea → Prop)
    (some_adequate : ∃ i, adequate i) (p53 : ∀ i, adequate i → gladThrough i)
    (p9 : ∀ i, desiresThrough i) :
    (∃ i, adequate i ∧ gladThrough i) ∧ ∃ i, adequate i ∧ desiresThrough i :=
  let ⟨i, h⟩ := some_adequate
  ⟨⟨i, h, p53 i h⟩, i, h, p9 i⟩

/-- P59: no active affect is a pain, pain being a loss of power and activity not
being one. -/
theorem p59 {Affect : Type} (active pain lessens : Affect → Prop)
    (p11 : ∀ a, pain a → lessens a) (p1 : ∀ a, active a → ¬ lessens a) :
    ∀ a, active a → ¬ pain a :=
  fun a h hp => p1 a h (p11 a hp)

end Spinoza.E3
