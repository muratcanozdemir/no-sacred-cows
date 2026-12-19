import Spinoza.Bondage

/-! Part V. Checked against the Elwes translation.

One theorem per proposition, named after it, on the same terms as Part IV. -/

namespace Spinoza.E5

/-! ### P1-P10: remedies for the affects -/

/-- P1: images in the body are associated as ideas in the mind are: the mind's
association is an order of ideas, the body's an order of things, and the two
orders are one (II, P7). -/
theorem p1 {T : Type} (mindLink bodyLink ideaOrder thingOrder : T → T → Prop)
    (mind_ : ∀ a b, mindLink a b ↔ ideaOrder a b)
    (body : ∀ a b, bodyLink a b ↔ thingOrder a b)
    (ii7 : ∀ a b, ideaOrder a b ↔ thingOrder a b) (a b : T) :
    mindLink a b ↔ bodyLink a b :=
  (mind_ a b).trans ((ii7 a b).trans (body a b).symm)

/-- P2: love and hate are joy and pain with the idea of an outside cause; without
the idea they are gone. -/
theorem p2 (joy causeIdea love : Prop) (def6 : love ↔ joy ∧ causeIdea)
    (removed : ¬ causeIdea) : ¬ love :=
  fun h => removed (def6.mp h).2

/-- P3: a passion ceases to be one when we form a clear idea of it, that idea
differing from it only in conception (II, P21). -/
theorem p3 {I : Type} (clear passion : I → Prop) (ideaOf : I → I)
    (ii21 : ∀ e, ideaOf e = e) (def_ : ∀ e, passion e → ¬ clear e) (e : I)
    (formed : clear (ideaOf e)) : ¬ passion e :=
  fun p => def_ e p (ii21 e ▸ formed)

/-- Without the identity, a clear idea of a confused one leaves it confused. -/
theorem p3_needs_identity :
    ∃ (clear passion : Bool → Prop) (ideaOf : Bool → Bool),
      (∀ e, passion e → ¬ clear e) ∧ clear (ideaOf false) ∧ passion false :=
  ⟨(· = true), (· = false), fun _ => true,
   fun _ p c => Bool.noConfusion (p.symm.trans c), rfl, rfl⟩

/-- P3 corollary: the better an affect is known, the more it is in our power, if
what of it is known is just what is no longer passive (III, P3). -/
theorem p3c (known passive : Nat → Nat) (total : Nat)
    (iii3 : ∀ a, passive a + known a = total)
    {a b : Nat} (h : known a < known b) : passive b < passive a := by
  have := iii3 a; have := iii3 b; omega

/-- P4: of every modification of the body we can form some clear conception,
there being something in it common to all things. -/
theorem p4 {M P : Type} (has : M → P → Prop) (common clear : P → Prop)
    (some_ : ∀ m, ∃ p, has m p ∧ common p) (ii38 : ∀ p, common p → clear p) (m : M) :
    ∃ p, has m p ∧ clear p :=
  let ⟨p, h, c⟩ := some_ m
  ⟨p, h, ii38 p c⟩

/-- A clear conception of something in it is not one of all of it. -/
theorem p4_not_of_the_whole :
    ∃ (has : Unit → Bool → Prop) (clear : Bool → Prop),
      (∃ p, has () p ∧ clear p) ∧ ¬ ∀ p, has () p → clear p :=
  ⟨fun _ _ => True, (· = true), ⟨true, trivial, rfl⟩,
   fun h => Bool.noConfusion (h false trivial)⟩

/-- P4 corollary: so of every affect. -/
theorem p4c {A M : Type} (of_ : A → M) (clearConception : M → Prop)
    (p4 : ∀ m, clearConception m) (a : A) : clearConception (of_ a) :=
  p4 (of_ a)

/-- P5: the affect towards a thing conceived simply is the greatest, that being
to conceive it as free (III, P49; IV, P11). -/
theorem p5 (simple free necessary other : Nat) (same : simple = free)
    (p49 : necessary < free) (p11 : other < necessary) :
    necessary < simple ∧ other < simple := by omega

/-- P6: understanding things as necessary, the mind is less subject to affects
than when it conceives them simply (P5), and feels less towards each thing,
seeing more causes besides it (I, P29; III, P48). -/
theorem p6 (simple free necessary other : Nat) (same : simple = free)
    (p49 : necessary < free) (p11 : other < necessary)
    (causes toward : Nat → Nat) (i29 : causes simple < causes necessary)
    (p48 : ∀ a b, causes a < causes b → toward b < toward a) :
    necessary < simple ∧ toward necessary < toward simple :=
  ⟨(p5 simple free necessary other same p49 p11).1, p48 _ _ i29⟩

/-- Only compared with that. To one who took a thing to be contingent, learning
that it is necessary strengthens the affect (IV, P11). -/
theorem p6_only_against_simple (simple necessary contingent : Nat)
    (p5 : necessary < simple) (p11 : contingent < necessary) :
    necessary < simple ∧ ¬ necessary < contingent := by omega

/-- P7: an affect from reason, being always there, outlasts contrary ones whose
causes are absent. -/
theorem p7 (rational : Nat) (other : Nat → Nat) (fades : ∀ t, other (t + 1) ≤ other t - 1) :
    ∃ t, other t ≤ rational := by
  have h : ∀ t, other t ≤ other 0 - t := by
    intro t
    induction t with
    | zero => omega
    | succ n ih => have := fades n; omega
  exact ⟨other 0, by have := h (other 0); omega⟩

/-- P8: more concurrent causes, stronger affect: several causes can do more than
few (III, P7), and an affect is as strong as its cause is powerful (IV, P5). -/
theorem p8 (power strength : List Nat → Nat)
    (iii7 : ∀ c cs, 0 < c → power cs < power (c :: cs))
    (iv5 : ∀ x y, power x < power y → strength x < strength y)
    (c : Nat) (cs : List Nat) (h : 0 < c) : strength cs < strength (c :: cs) :=
  iv5 _ _ (iii7 c cs h)

/-- P9: the same strength spread over more causes weighs less on each. -/
theorem p9 (strength few many : Nat) (some_ : 0 < few) (more : few ≤ many) :
    strength / many ≤ strength / few :=
  Nat.div_le_div_left more some_

/-- P10: unassailed by affects contrary to our nature, we can order the body's
states by the intellect. -/
theorem p10 (assailed impeded orders : Prop) (p27 : impeded → assailed)
    (p26 : ¬ impeded → orders) (free : ¬ assailed) : orders :=
  p26 fun i => free (p27 i)

/-! ### P11-P20: the love of God -/

/-- P11: an image referred to more objects is aroused more often. -/
theorem p11 {C : Type} (a b : C → Bool) (sub : ∀ c, a c = true → b c = true)
    (occasions : List C) : (occasions.filter a).length ≤ (occasions.filter b).length := by
  induction occasions with
  | nil => exact Nat.le_refl 0
  | cons c t ih =>
    by_cases h : a c = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_pos (sub c h)]
      exact Nat.succ_le_succ ih
    · rw [List.filter_cons_of_neg h]
      exact Nat.le_trans ih
        (List.Sublist.length_le (by
          rw [List.filter_cons]; split
          · exact List.sublist_cons_self _ _
          · exact List.Sublist.refl _))

/-- P12: images join more readily to what we understand clearly: that, being
common properties or deduced from them, is aroused more often (P11), and what is
aroused more often is more often joined (II, P18). -/
theorem p12 (understood : Nat → Prop) (often joins : Nat → Nat)
    (p11 : ∀ a b, understood a → ¬ understood b → often b < often a)
    (ii18 : ∀ a b, often a < often b → joins a < joins b)
    {clear other : Nat} (c : understood clear) (o : ¬ understood other) :
    joins other < joins clear :=
  ii18 _ _ (p11 _ _ c o)

/-- P13: the more images it is joined with, the more often an image is lively. -/
theorem p13 {C : Type} (a b : C → Bool) (sub : ∀ c, a c = true → b c = true)
    (occasions : List C) : (occasions.filter a).length ≤ (occasions.filter b).length :=
  p11 a b sub occasions

/-- P14: the mind can refer every image to the idea of God. -/
theorem p14 {M : Type} (clear referable : M → Prop) (p4 : ∀ m, clear m)
    (i15 : ∀ m, clear m → referable m) : ∀ m, referable m :=
  fun m => i15 m (p4 m)

/-- P15: who understands himself and his affects loves God. -/
theorem p15 (understands joy ideaOfGod loves : Prop) (p53 : understands → joy)
    (p14 : understands → ideaOfGod) (def6 : joy → ideaOfGod → loves)
    (h : understands) : loves :=
  def6 (p53 h) (p14 h)

/-- P16: this love holds the chief place, being fostered by every state. -/
theorem p16 {M : Type} (a godLove : M → Bool) (all : ∀ m, godLove m = true)
    (states : List M) : (states.filter a).length ≤ (states.filter godLove).length :=
  p11 a godLove (fun m _ => all m) states

/-- P17 and corollary: God has no passions, nor joy or pain, and so neither loves
nor hates. -/
theorem p17 (joy pain love hate : Prop) (nj : ¬ joy) (np : ¬ pain)
    (def6 : love → joy) (def7 : hate → pain) : ¬ love ∧ ¬ hate :=
  ⟨fun h => nj (def6 h), fun h => np (def7 h)⟩

/-- P18 and corollary: no one can hate God, the idea of God being adequate and no
pain active. -/
theorem p18 {A : Type} (aboutGod pain active hate : A → Prop)
    (p46 : ∀ a, aboutGod a → active a) (p59 : ∀ a, active a → ¬ pain a)
    (def7 : ∀ a, hate a → pain a) : ∀ a, aboutGod a → ¬ hate a :=
  fun a g h => p59 a (p46 a g) (def7 a h)

/-- P19: who loves God cannot try to be loved back: that is to want God not to be
God. -/
theorem p19 (triesToBeLoved wantsGodPassive wantsPain : Prop)
    (p17 : triesToBeLoved → wantsGodPassive) (p319 : wantsGodPassive → wantsPain)
    (p28 : ¬ wantsPain) : ¬ triesToBeLoved :=
  fun h => p28 (p319 (p17 h))

/-- P20: this love admits no envy, its good being common to all. -/
theorem p20 {Man : Type} (has : Man → Prop) (envies : Man → Man → Prop)
    (p36 : ∀ m, has m) (def23 : ∀ m n, envies m n → ¬ (has m ∧ has n)) :
    ∀ m n, ¬ envies m n :=
  fun m n h => def23 m n h ⟨p36 m, p36 n⟩

/-! ### P21-P31: the eternity of the mind -/

/-- P21: the mind imagines and remembers only while the body lasts. -/
theorem p21 {Time : Type} (imagines bodyLasts : Time → Prop)
    (ii8 : ∀ t, imagines t → bodyLasts t) (t : Time) (gone : ¬ bodyLasts t) :
    ¬ imagines t :=
  fun h => gone (ii8 t h)

/-- P22: in God there is an idea of each body's essence under the form of
eternity. -/
theorem p22 {E I : Type} (ofEssence : I → E → Prop) (eternal : I → Prop)
    (ii3 : ∀ e, ∃ i, ofEssence i e) (i16 : ∀ i e, ofEssence i e → eternal i) (e : E) :
    ∃ i, ofEssence i e ∧ eternal i :=
  let ⟨i, h⟩ := ii3 e
  ⟨i, h, i16 i e h⟩

/-- P23: something of the mind is eternal, if that idea in God belongs to the
mind. -/
theorem p23 {I : Type} (inMind eternal ofBodyEssence : I → Prop)
    (p22 : ∃ i, ofBodyEssence i ∧ eternal i)
    (belongs : ∀ i, ofBodyEssence i → inMind i) : ∃ i, inMind i ∧ eternal i :=
  let ⟨i, o, e⟩ := p22
  ⟨i, belongs i o, e⟩

/-- The eternal idea in God need not be any part of the mind. -/
theorem p23_needs_belonging :
    ∃ (inMind eternal ofBodyEssence : Bool → Prop),
      (∃ i, ofBodyEssence i ∧ eternal i) ∧ ¬ ∃ i, inMind i ∧ eternal i :=
  ⟨(· = false), (· = true), (· = true), ⟨true, rfl, rfl⟩,
   fun ⟨_, a, b⟩ => Bool.noConfusion (a.symm.trans b)⟩

/-- P24: the more we understand particular things, the more God. -/
theorem p24 (things god : Nat → Nat) (i25 : ∀ n, god n = things n) {a b : Nat}
    (h : things a < things b) : god a < god b := by rw [i25, i25]; exact h

/-- P25: the highest endeavour and virtue is the third kind of knowledge. -/
theorem p25 (third god highest : Nat → Nat) (p24 : ∀ a b, third a < third b → god a < god b)
    (p28 : ∀ a b, god a < god b → highest a < highest b) {a b : Nat}
    (h : third a < third b) : highest a < highest b :=
  p28 a b (p24 a b h)

/-- P26: the fitter the mind is for it, the more it desires it. -/
theorem p26 (fit desire : Nat → Nat) (def1 : ∀ m, desire m = fit m) {a b : Nat}
    (h : fit a < fit b) : desire a < desire b := by rw [def1, def1]; exact h

/-- P27: from it comes the highest contentment there can be. -/
theorem p27 (knows content : Nat → Nat)
    (def2 : ∀ a b, knows a ≤ knows b → content a ≤ content b) (most : Nat)
    (p25 : ∀ a, knows a ≤ knows most) : ∀ a, content a ≤ content most :=
  fun a => def2 a most (p25 a)

/-- P28: the desire for it comes from adequate knowledge, not from imagination. -/
theorem p28 {K : Type} (confused adequate third : K → Prop) (from_ : K → K → Prop)
    (ii40 : ∀ a b, third b → from_ a b → adequate a) (excl : ∀ a, adequate a → ¬ confused a)
    {a b : K} (t : third b) (f : from_ a b) : ¬ confused a :=
  excl a (ii40 a b t f)

/-- P29: what the mind understands as eternal it does not get from conceiving the
body's present existence. -/
theorem p29 {K : Type} (fromPresent temporal eternal : K → Prop)
    (p21 : ∀ k, fromPresent k → temporal k) (d8 : ∀ k, temporal k → ¬ eternal k) :
    ∀ k, eternal k → ¬ fromPresent k :=
  fun k e f => d8 k (p21 k f) e

/-- P30: knowing itself under the form of eternity, the mind knows God. -/
theorem p30 (underEternity throughGod knowsGod : Prop) (d8 : underEternity → throughGod)
    (i1 : throughGod → knowsGod) (h : underEternity) : knowsGod :=
  i1 (d8 h)

/-- P31: the third kind of knowledge has the mind as its formal cause, so far as
it is eternal. -/
theorem p31 (eternalMind knowsGod third : Prop) (p30 : eternalMind → knowsGod)
    (p40 : knowsGod → third) (h : eternalMind) : third :=
  p40 (p30 h)

/-! ### P32-P42: intellectual love and blessedness -/

/-- P32 and corollary: from it comes love of God, joy with God as cause. -/
theorem p32 (third joy godAsCause love : Prop) (p27 : third → joy)
    (p30 : third → godAsCause) (def6 : joy → godAsCause → love) (h : third) : love :=
  def6 (p27 h) (p30 h)

/-- P33: that love is eternal: the knowledge it arises from is eternal, the mind
causing it being so (P31), and the love likewise, if eternity passes from cause
to effect (I, A3 is cited for this). -/
theorem p33 {T : Type} (causes : T → T → Prop) (eternal : T → Prop)
    (inherit : ∀ a b, causes a b → eternal a → eternal b) {mind knowledge love : T}
    (p23 : eternal mind) (p31 : causes mind knowledge)
    (p32c : causes knowledge love) : eternal love :=
  inherit _ _ p32c (inherit _ _ p31 p23)

/-- I, A3 says an effect follows from its cause, not that it shares its
eternity. -/
theorem p33_needs_inheritance :
    ∃ (causes : Bool → Bool → Prop) (eternal : Bool → Prop),
      causes true false ∧ eternal true ∧ ¬ eternal false :=
  ⟨fun _ _ => True, (· = true), trivial, rfl, Bool.noConfusion⟩

/-- P34: passions belong to the mind only while the body lasts. -/
theorem p34 {Time : Type} (passion imagines bodyLasts : Time → Prop)
    (def_ : ∀ t, passion t → imagines t) (p21 : ∀ t, imagines t → bodyLasts t) :
    ∀ t, passion t → bodyLasts t :=
  fun t h => p21 t (def_ t h)

/-- P34 corollary: only intellectual love is eternal. -/
theorem p34c {L : Type} (intellectual passion eternal : L → Prop)
    (two : ∀ l, intellectual l ∨ passion l) (p34 : ∀ l, passion l → ¬ eternal l) :
    ∀ l, eternal l → intellectual l :=
  fun l e => (two l).resolve_right fun p => p34 l p e

/-- P35: God loves himself with an infinite intellectual love. -/
theorem p35 (perfection rejoices ideaOfSelf loves : Prop) (d6 : perfection)
    (ii3 : perfection → rejoices ∧ ideaOfSelf)
    (def6 : rejoices → ideaOfSelf → loves) : loves :=
  def6 (ii3 d6).1 (ii3 d6).2

/-- If that love is love as III defines it, a joy, P17 and P35 cannot both
hold. -/
theorem p35_against_p17 (joy love : Prop) (p17 : ¬ joy) (def6 : love → joy)
    (p35 : love) : False :=
  p17 (def6 p35)

/-- P36 and corollary: the mind's love of God is an act of the mind regarding
itself with God as cause (P32), that is, of God regarding himself (II, P11
corollary), which is part of God's love of himself (P35). -/
theorem p36 {Act : Type} (loveOfMind mindSelfRegard godSelfRegard loveOfGod : Act → Prop)
    (p32 : ∀ a, loveOfMind a → mindSelfRegard a)
    (ii11 : ∀ a, mindSelfRegard a → godSelfRegard a)
    (p35 : ∀ a, godSelfRegard a → loveOfGod a)
    (a : Act) (h : loveOfMind a) : loveOfGod a :=
  p35 a (ii11 a (p32 a h))

/-- P37: nothing can be contrary to that love, it being an eternal truth. -/
theorem p37 {T : Type} (true_ : Prop) (contraryTo : T → Prop) (h : true_)
    (falsifies : ∀ t, contraryTo t → ¬ true_) : ¬ ∃ t, contraryTo t :=
  fun ⟨t, c⟩ => falsifies t c h

/-- P38: the more the mind understands, the more of it lasts and the less it
fears. -/
theorem p38 (understood lasting touched whole : Nat → Nat)
    (p29 : ∀ a, lasting a = understood a) (p37 : ∀ a, touched a = whole a - lasting a)
    {a b : Nat} (same : whole a = whole b) (h : understood a < understood b)
    (within : understood b ≤ whole b) : touched b < touched a := by
  rw [p37, p37, p29, p29]; omega

/-- P39: a body fit for many things goes with a mind mostly eternal. -/
theorem p39 (fit unassailed orders loves mostlyEternal : Prop) (p38 : fit → unassailed)
    (p10 : unassailed → orders) (p15 : orders → loves) (p33 : loves → mostlyEternal)
    (h : fit) : mostlyEternal :=
  p33 (p15 (p10 (p38 h)))

/-- P40: the more perfect a thing, the more it acts, and conversely. -/
theorem p40 (perfection action : Nat → Nat) (def6 : ∀ x, action x = perfection x)
    (a b : Nat) : perfection a < perfection b ↔ action a < action b := by
  rw [def6, def6]

/-- P40 corollary: the part of the mind that lasts is more perfect than the part
that perishes. -/
theorem p40c (perfect : Nat → Nat) (lasting perishing : Nat) (active : Nat → Prop)
    (e : active lasting) (p : ¬ active perishing)
    (p40 : ∀ a b, active a → ¬ active b → perfect b < perfect a) :
    perfect perishing < perfect lasting :=
  p40 _ _ e p

/-- P41: piety would come first even if we did not know the mind to be eternal,
its grounds in IV not using that. -/
theorem p41 (grounds eternity primacy : Prop) (iv : grounds → primacy) (g : grounds) :
    (eternity → primacy) ∧ (¬ eternity → primacy) :=
  ⟨fun _ => iv g, fun _ => iv g⟩

/-- P42: blessedness is virtue itself, and we govern lusts because we have it. -/
theorem p42 (blessed virtue understands controls : Prop) (def8 : blessed ↔ virtue)
    (p32 : blessed → understands) (p3 : understands → controls) :
    (blessed ↔ virtue) ∧ (blessed → controls) :=
  ⟨def8, fun h => p3 (p32 h)⟩

end Spinoza.E5
