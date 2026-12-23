import Spinoza.Freedom
import Spinoza.Ledger
import Spinoza.Essence
import Spinoza.Following
import Spinoza.Reason
import Spinoza.Mind

/-! Propositions of Parts I to III that had no theorem of their own. Checked
against the Elwes translation, on the same terms as Part IV. -/

namespace Spinoza.E1

/-- P4: things are distinguished by attributes or by modifications; setting
modifications aside (P1), by attributes alone. -/
theorem p4 {T A M : Type} (has : T → A → Prop) (modes : T → M → Prop)
    (distinguished : ∀ s t, s ≠ t → (¬ ∀ a, has s a ↔ has t a) ∨ ¬ ∀ m, modes s m ↔ modes t m)
    (aside : ∀ s t, (∀ a, has s a ↔ has t a) → ∀ m, modes s m ↔ modes t m)
    {s t : T} (ne : s ≠ t) : ¬ ∀ a, has s a ↔ has t a :=
  fun same => (distinguished s t ne).elim (fun h => h same) fun h => h (aside s t same)

/-- P11, second proof: had God no existence there would be a reason preventing
it, within God's nature or outside it. Within, it would be a contradiction;
outside, a substance of the same nature would be God (P5), and one of another
nature can prevent nothing (P2, P3). -/
theorem p11 {T : Type} (exists_ : T → Prop) (prevents sameNature : T → T → Prop)
    (god : T) (psr : ¬ exists_ god → ∃ r, prevents r god)
    (noContradiction : ¬ prevents god god)
    (p5 : ∀ r, sameNature r god → r = god)
    (p3 : ∀ r, ¬ sameNature r god → ¬ prevents r god) : exists_ god :=
  Classical.byContradiction fun absent =>
    let ⟨r, h⟩ := psr absent
    (Classical.em (sameNature r god)).elim
      (fun same => noContradiction (p5 r same ▸ h)) (fun other => p3 r other h)

/-- The same two steps prove the existence of two beings that exclude each
other, unless one of them is shown to be prevented. -/
theorem p11_needs_consistency (exists_ prevented : Bool → Prop)
    (psr : ∀ x, ¬ prevented x → exists_ x) (excl : ¬ (exists_ false ∧ exists_ true)) :
    prevented false ∨ prevented true :=
  (Classical.em (prevented false)).imp id fun h =>
    Classical.byContradiction fun g => excl ⟨psr _ h, psr _ g⟩

/-- P19: God and his attributes are eternal, existence belonging to their
essence (D8). -/
theorem p19 {T : Type} (necessary eternal : T → Prop) (p11 : ∀ x, necessary x)
    (d8 : ∀ x, necessary x → eternal x) (x : T) : eternal x :=
  d8 x (p11 x)

/-- P21: what follows from the absolute nature of an attribute is not finite, if
it leaves nothing of its kind outside it to limit it. -/
theorem p21 {M : Type} (absolute finite : M → Prop) (limits : M → M → Prop)
    (d2 : ∀ x, finite x → ∃ y, y ≠ x ∧ limits y x)
    (whole : ∀ x y, absolute x → limits y x → y = x) {x : M} (h : absolute x) :
    ¬ finite x :=
  fun f =>
    let ⟨y, ne, l⟩ := d2 x f
    ne (whole x y h l)

/-- P22: nor is what follows from such an infinite modification. -/
theorem p22 {M : Type} (absolute : M → Prop) (infinite : M → Prop) (from_ : M → M → Prop)
    (inherit : ∀ x y, from_ x y → infinite x → infinite y)
    (p21 : ∀ x, absolute x → infinite x) {x y : M} (h : absolute x) (f : from_ x y) :
    infinite y :=
  inherit x y f (p21 x h)

/-- P26: what is determined to act is determined by God. -/
theorem p26 {T : Type} (god : T) (causes determines : T → T → Prop)
    (i16 : ∀ x y, determines x y → x = god ∧ causes god y) {x y : T}
    (h : determines x y) : causes god y :=
  (i16 x y h).2

/-- P29: nothing is contingent, all being determined by the necessary nature. -/
theorem p29 {F : Frame} (nature : NatureNecessary F) (det : NatureDetermines F) :
    Necessitarian F :=
  p33 nature det

end Spinoza.E1

namespace Spinoza.E2

/-! ### P1-P12 -/

/-- P1 and P2: thought, and likewise extension, is an attribute of God, its
particular modes being conceived through it. -/
theorem p1 {M A : Type} (conceivedThrough : M → A → Prop) (ofGod : A → Prop) (a : A)
    (some_ : ∃ m, conceivedThrough m a)
    (i25 : ∀ m b, conceivedThrough m b → ofGod b) : ofGod a :=
  let ⟨m, h⟩ := some_
  i25 m a h

theorem p2 {M A : Type} (conceivedThrough : M → A → Prop) (ofGod : A → Prop)
    (extension : A) (some_ : ∃ m, conceivedThrough m extension)
    (i25 : ∀ m b, conceivedThrough m b → ofGod b) : ofGod extension :=
  p1 conceivedThrough ofGod extension some_ i25

/-- P3: in God there is the idea of all that follows from his essence. -/
theorem p3 {T : Type} (follows canThink thinks : T → Prop)
    (ii1 : ∀ x, follows x → canThink x) (i35 : ∀ x, canThink x → thinks x) :
    ∀ x, follows x → thinks x :=
  fun x h => i35 x (ii1 x h)

/-- P4: the idea of God can only be one, God being one. -/
theorem p4 {G I : Type} (ideaOf : I → G → Prop) (one : ∀ g h : G, g = h)
    (byObject : ∀ i j g, ideaOf i g → ideaOf j g → i = j)
    {i j : I} {g h : G} (a : ideaOf i g) (b : ideaOf j h) : i = j :=
  byObject i j g a (one h g ▸ b)

/-- P5: ideas are caused by God as thinking, not by their objects. -/
theorem p5 (A : Attributed) (a4 : InheritsFromCause A) (own : InvolvesOwn A)
    (only : InvolvesOnlyOwn A) {cause idea : A.Mode} (h : A.causes cause idea) :
    A.attrOf cause = A.attrOf idea :=
  Spinoza.p6 a4 own only h

/-- P8: ideas of things that do not exist are in God's idea as their essences are
in the attributes. -/
theorem p8 {T : Type} (inAttribute inIdea : T → Prop)
    (ii7 : ∀ x, inAttribute x ↔ inIdea x) (x : T) (h : inAttribute x) : inIdea x :=
  (ii7 x).mp h

/-- P9: the idea of a particular thing is caused by the idea of another, by I,
P28 and II, P7. -/
theorem p9 {T I : Type} (idea : T → I) (causes : T → T → Prop) (depends : I → I → Prop)
    (i28 : ∀ y, ∃ x, causes x y) (ii7 : ∀ x y, causes x y → depends (idea x) (idea y))
    (y : T) : ∃ x, depends (idea x) (idea y) :=
  let ⟨x, h⟩ := i28 y
  ⟨x, ii7 x y h⟩

/-- P11: the first thing in a human mind is the idea of an actual, finite thing. -/
theorem p11 {I : Type} (first ofNonexistent ofInfinite ofActualFinite : I → Prop)
    (cases_ : ∀ i, ofNonexistent i ∨ ofInfinite i ∨ ofActualFinite i)
    (ii8c : ∀ i, first i → ¬ ofNonexistent i) (ii_a1 : ∀ i, first i → ¬ ofInfinite i)
    (i : I) (h : first i) : ofActualFinite i :=
  ((cases_ i).resolve_left (ii8c i h)).resolve_left (ii_a1 i h)

/-- P12: whatever happens in the object of the mind is perceived by it. -/
theorem p12 {E : Type} (happens inGodAsMind perceived : E → Prop)
    (ii9c : ∀ e, happens e → inGodAsMind e)
    (ii11c : ∀ e, inGodAsMind e → perceived e) : ∀ e, happens e → perceived e :=
  fun e h => ii11c e (ii9c e h)

/-! ### P14-P31: the body, imagination, and what the mind knows of them -/

/-- P14: the more ways the body can be affected, the more the mind perceives. -/
theorem p14 {E : Type} (perceived : E → Bool) (happens : List E)
    (ii12 : ∀ e ∈ happens, perceived e = true) :
    (happens.filter perceived).length = happens.length := by
  rw [List.filter_eq_self.mpr ii12]

/-- P15: the idea of a composite body is composed of ideas of its parts. -/
theorem p15 {P I : Type} (idea : P → I) (parts : List P) (many : 2 ≤ parts.length) :
    2 ≤ (parts.map idea).length := by simpa using many

/-- P16: the idea of an affection involves the natures of both bodies. The mode
follows from both natures (the axiom after Lemma III), and the idea of an effect
involves its causes (I, A4). -/
theorem p16 {M I : Type} (followsFrom : M → M → Prop) (idea : M → I)
    (involves : I → M → Prop) {affection own external : M}
    (both : followsFrom affection own ∧ followsFrom affection external)
    (i_a4 : ∀ e c, followsFrom e c → involves (idea e) c) :
    involves (idea affection) own ∧ involves (idea affection) external :=
  ⟨i_a4 _ _ both.1, i_a4 _ _ both.2⟩

/-- P17: the mind regards an external body as present until something excludes
it: while affected it has the idea of the mode (P12), which involves the external
body's nature (P16) and so posits it. -/
theorem p17 (affected hasIdea positsExternal excluded present : Prop)
    (p12 : affected → hasIdea) (p16 : hasIdea → positsExternal)
    (posits : positsExternal → ¬ excluded → present)
    (a : affected) (n : ¬ excluded) : present :=
  posits (p16 (p12 a)) n

/-- P18: bodies that affected us together are recalled together: imagining one,
the body is disposed as it then was (P17 corollary), and so disposed the mind
imagined both. -/
theorem p18 {Moment A : Type} (imagines : Moment → A → Prop)
    (disposedAsThen : Moment → Prop) {a b : A}
    (p17c : ∀ t, imagines t a → disposedAsThen t)
    (hypothesis : ∀ t, disposedAsThen t → imagines t a ∧ imagines t b) :
    ∀ t, imagines t a → imagines t b :=
  fun t h => (hypothesis t (p17c t h)).2

/-- P19: the mind knows its body only through ideas of its affections. Knowledge
of the body not by way of an affection is in God as affected by many other ideas,
so not in our mind (P9, P11 corollary). That the two ways are all there are is
assumed. -/
theorem p19 {K : Type} (ofBody inMind viaAffection direct : K → Prop)
    (ways : ∀ k, ofBody k → viaAffection k ∨ direct k)
    (ii11c : ∀ k, direct k → ¬ inMind k) :
    ∀ k, ofBody k → inMind k → viaAffection k :=
  fun k b m => (ways k b).resolve_right fun d => ii11c k d m

/-- P20: there is in God an idea of the mind as of the body. -/
theorem p20 {T : Type} (inGod : T → Prop) (ideaOf : T → T) (mind : T)
    (ii3 : ∀ x, inGod (ideaOf x)) : inGod (ideaOf mind) :=
  ii3 mind

/-- P23: the mind knows itself only through ideas of the affections. Direct
self-knowledge would be referred to God as direct knowledge of the body is (P20),
which the mind lacks (P19). -/
theorem p23 {K : Type} (ofSelf inMind viaAffection directSelf directBody : K → Prop)
    (ways : ∀ k, ofSelf k → viaAffection k ∨ directSelf k)
    (p20 : ∀ k, directSelf k → inMind k → ∃ j, directBody j ∧ inMind j)
    (p19 : ∀ j, directBody j → ¬ inMind j) :
    ∀ k, ofSelf k → inMind k → viaAffection k :=
  fun k s m => (ways k s).resolve_right fun d =>
    let ⟨j, body, mj⟩ := p20 k d m
    p19 j body mj

/-- P24, P25, P27: no adequate idea of the body's parts, of external bodies or of
the body, each being a particular. An instance of `no_adequate`. -/
theorem p24 {I : Intellect} (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i) (mind : I.Idea → Prop) (ideas : List I.Idea)
    (finite : ∀ i, mind i → i ∈ ideas) {part : I.Idea} (h : particular part) :
    ¬ Adequate I mind part :=
  no_adequate particular p9 no_loop mind ideas finite h

theorem p25 {I : Intellect} (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i) (mind : I.Idea → Prop) (ideas : List I.Idea)
    (finite : ∀ i, mind i → i ∈ ideas) {external : I.Idea} (h : particular external) :
    ¬ Adequate I mind external :=
  p24 particular p9 no_loop mind ideas finite h

/-- P26: external bodies are perceived only through affections of our own. -/
theorem p26 {B : Type} (affects perceived : B → Prop) (only : ∀ b, perceived b → affects b)
    (b : B) (h : ¬ affects b) : ¬ perceived b :=
  fun p => h (only b p)

theorem p27 {I : Intellect} (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i) (mind : I.Idea → Prop) (ideas : List I.Idea)
    (finite : ∀ i, mind i → i ∈ ideas) {body : I.Idea} (h : particular body) :
    ¬ Adequate I mind body :=
  p24 particular p9 no_loop mind ideas finite h

/-- P28: ideas of affections, referred to the mind alone, are confused, being
conclusions without premises. -/
theorem p28 {I : Type} (adequate confused premisesPresent : I → Prop)
    (needs : ∀ i, adequate i → premisesPresent i)
    (def_ : ∀ i, ¬ adequate i → confused i) (i : I) (h : ¬ premisesPresent i) :
    confused i :=
  def_ i fun a => h (needs i a)

/-- P29: nor does the idea of that idea give adequate knowledge of the mind. -/
theorem p29 {I : Type} (adequate : I → Prop) (ideaOf : I → I)
    (a6 : ∀ i, adequate (ideaOf i) → adequate i) (i : I) (h : ¬ adequate i) :
    ¬ adequate (ideaOf i) :=
  fun a => h (a6 i a)

/-- P30 and P31: our knowledge of durations is very inadequate, depending on the
whole order of causes. -/
theorem p30 {I : Intellect} (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i) (mind : I.Idea → Prop) (ideas : List I.Idea)
    (finite : ∀ i, mind i → i ∈ ideas) {duration : I.Idea} (h : particular duration) :
    ¬ Adequate I mind duration :=
  p24 particular p9 no_loop mind ideas finite h

theorem p31 {I : Intellect} (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i) (mind : I.Idea → Prop) (ideas : List I.Idea)
    (finite : ∀ i, mind i → i ∈ ideas) {duration : I.Idea} (h : particular duration) :
    ¬ Adequate I mind duration :=
  p24 particular p9 no_loop mind ideas finite h

/-! ### P32-P49: truth, falsity, reason and will -/

/-- P32: all ideas, as referred to God, are true, agreeing with their objects. -/
theorem p32 {I : Type} (agrees true_ : I → Prop) (ii7c : ∀ i, agrees i)
    (a6 : ∀ i, agrees i → true_ i) (i : I) : true_ i :=
  a6 i (ii7c i)

/-- P33: nothing positive makes an idea false: it could be neither in God nor out
of him. -/
theorem p33 {Q I : Type} (has : I → Q → Prop) (inGod true_ : I → Prop)
    (falsifier : Q → Prop) (i15 : ∀ i, inGod i) (p32 : ∀ i, inGod i → true_ i)
    (def_ : ∀ i q, has i q → falsifier q → ¬ true_ i) (i : I) (q : Q) (h : has i q) :
    ¬ falsifier q :=
  fun f => def_ i q h f (p32 i (i15 i))

/-- P34: an idea adequate in us is true. -/
theorem p34 {I : Type} (adequateInUs inGod true_ : I → Prop)
    (ii11c : ∀ i, adequateInUs i → inGod i) (p32 : ∀ i, inGod i → true_ i)
    (i : I) (h : adequateInUs i) : true_ i :=
  p32 i (ii11c i h)

/-- P35: falsity is a privation of knowledge, not mere absence of it. -/
theorem p35 (positive ignorance privation falsity : Prop)
    (cases_ : falsity → positive ∨ ignorance ∨ privation) (p33 : ¬ positive)
    (err : falsity → ¬ ignorance) (h : falsity) : privation :=
  ((cases_ h).resolve_left p33).resolve_left (err h)

/-- P36: inadequate ideas follow with the same necessity as adequate ones. -/
theorem p36 {I : Type} (inGod necessary : I → Prop) (i15 : ∀ i, inGod i)
    (ii6 : ∀ i, inGod i → necessary i) (i : I) : necessary i :=
  ii6 i (i15 i)

/-- P37: what is common to all is the essence of no particular thing, being
there without it (II, D2). -/
theorem p37 {T : Type} (thereWithout ofEssence : T → T → Prop) {common b : T}
    (all : thereWithout common b) (d2 : ofEssence common b → ¬ thereWithout common b) :
    ¬ ofEssence common b :=
  fun h => d2 h all

/-- P41: only the first kind of knowledge can be false. -/
theorem p41 {I : Type} (first higher adequate false_ : I → Prop)
    (kinds : ∀ i, higher i → adequate i) (p34 : ∀ i, adequate i → ¬ false_ i)
    (all : ∀ i, first i ∨ higher i) (i : I) (h : false_ i) : first i :=
  (all i).resolve_right fun k => p34 i (kinds i k) h

/-- P42: it is reason and intuition that tell true from false. -/
theorem p42 {K : Type} (distinguishes adequate higher : K → Prop)
    (needs : ∀ k, distinguishes k → adequate k) (kinds : ∀ k, adequate k → higher k) :
    ∀ k, distinguishes k → higher k :=
  fun k h => kinds k (needs k h)

/-- P44: reason regards things as necessary, that being how they are. -/
theorem p44 {T : Type} (byReason asTheyAre necessary : T → Prop)
    (ii41 : ∀ x, byReason x → asTheyAre x) (i29 : ∀ x, asTheyAre x → necessary x) :
    ∀ x, byReason x → necessary x :=
  fun x h => i29 x (ii41 x h)

/-- P45: every idea of an actual thing involves God's essence: the thing has its
cause in an attribute (P6), the idea of an effect involves its cause (I, A4),
and an attribute expresses God's essence (I, D6). -/
theorem p45 {I T : Type} (ideaOf involves : I → T → Prop) (attributeOf : T → T)
    (involvesGod : I → Prop)
    (ii6_a4 : ∀ i x, ideaOf i x → involves i (attributeOf x))
    (i_d6 : ∀ i x, involves i (attributeOf x) → involvesGod i)
    (i : I) (x : T) (h : ideaOf i x) : involvesGod i :=
  i_d6 i x (ii6_a4 i x h)

/-- P46: that knowledge is adequate: every idea involves it (P45), so it is
common, in part and whole alike, and what is common is adequately known (P38). -/
theorem p46 {I : Type} (involves : I → I → Prop) (common adequate : I → Prop)
    (god : I) (p45 : ∀ i, involves i god)
    (universal : (∀ i, involves i god) → common god)
    (p38 : ∀ i, common i → adequate i) : adequate god :=
  p38 god (universal p45)

/-- P48: there is no free will, each volition having a cause, and that a cause. -/
theorem p48 {V : Type} (causes : V → V → Prop) (free : V → Prop)
    (i28 : ∀ v, ∃ u, causes u v) (d7 : ∀ v, free v → ¬ ∃ u, causes u v) (v : V) :
    ¬ free v :=
  fun f => d7 v f (i28 v)

/-- P49: volition and idea are one: neither can be or be conceived without the
other, so each is of the other's essence (D2), "and is nothing besides". That
last step is the premise that carries the identity. -/
theorem p49 {T : Type} (needs ofEssence : T → T → Prop) {volition idea : T}
    (ii_a3 : needs volition idea) (involves : needs idea volition)
    (d2 : ∀ a b, needs a b → needs b a → ofEssence a b)
    (nothingBesides : ∀ a b, ofEssence a b → a = b) : volition = idea :=
  nothingBesides _ _ (d2 _ _ ii_a3 involves)

/-- Mutual dependence does not by itself give identity. Roles in one exchange: a
buyer is conceived through a seller and a seller through a buyer, and they are two. -/
inductive Role | buyer | seller
  deriving DecidableEq

/-- A role is conceived through the other role of the same exchange. -/
def Role.other : Role → Role
  | .buyer => .seller
  | .seller => .buyer

theorem p49_needs_identity :
    ∃ needs : Role → Role → Prop, needs .buyer .seller ∧ needs .seller .buyer ∧
      Role.buyer ≠ Role.seller ∧ ∀ r s, needs r s ↔ s = r.other :=
  ⟨fun r s => s = r.other, rfl, rfl, by decide, fun _ _ => Iff.rfl⟩

end Spinoza.E2

namespace Spinoza.E3

/-- P7: the endeavour is the thing's actual essence, its power being only what
follows from its nature. -/
theorem p7 {T : Type} (follows endeavour : T → Prop)
    (power : ∀ x, endeavour x ↔ follows x) : endeavour = follows :=
  funext fun x => propext (power x)

/-- P8: the endeavour involves no fixed time, or the thing would end by itself. -/
theorem p8 (a : Alone) (p6 : Persists a) : ¬ ∃ n, a.at_ n = none :=
  fun ⟨n, h⟩ => by
    have := p6 n
    rw [h] at this
    exact Bool.noConfusion this

/-- P9: the mind, with ideas clear or confused, endeavours to persist, and knows
it does. -/
theorem p9 {M : Type} (endeavours conscious : M → Prop) (mind : M)
    (p7 : endeavours mind) (ii23 : endeavours mind → conscious mind) :
    endeavours mind ∧ conscious mind :=
  ⟨p7, ii23 p7⟩

/-- P10: an idea excluding our body's existence cannot be in our mind: what would
destroy the body cannot be in it (P5), and what is not in the body has no idea in
the mind of that body (II, P9 corollary; II, P13). -/
theorem p10 {T I : Type} (inBody destroysBody : T → Prop) (inMind : I → Prop)
    (idea : T → I) (p5 : ∀ x, destroysBody x → ¬ inBody x)
    (ii9c : ∀ x, inMind (idea x) → inBody x) (x : T) (h : destroysBody x) :
    ¬ inMind (idea x) :=
  fun m => p5 x h (ii9c x m)

end Spinoza.E3

/-! The arguments themselves for propositions that otherwise have only a
counterexample. -/

namespace Spinoza.E1

/-- P9: more reality, more attributes, if reality is counted by attributes, as
the note to P10 says it is. -/
theorem p9 (reality attributes : Nat → Nat)
    (note10 : ∀ a b, attributes a < attributes b ↔ reality a < reality b)
    {a b : Nat} (h : reality a < reality b) : attributes a < attributes b :=
  (note10 a b).mpr h

end Spinoza.E1

namespace Spinoza.E3

/-- P6: nothing in a thing destroys it (P4), and it is opposed to what would
(P5), so it endeavours to persist. -/
theorem p6 {T : Type} (selfDestroys opposed endeavours : T → Prop)
    (p4 : ∀ x, ¬ selfDestroys x) (p5 : ∀ x, ¬ selfDestroys x → opposed x)
    (so : ∀ x, opposed x → endeavours x) (x : T) : endeavours x :=
  so x (p5 x (p4 x))

/-- P11: what raises or lowers the body's power raises or lowers the mind's, the
mind's power being in proportion to the body's (II, P13, note). -/
theorem p11 {S : Type} (body mind : S → Nat)
    (ii13 : ∀ a b, body a < body b ↔ mind a < mind b) {a b : S} :
    (body a < body b → mind a < mind b) ∧ (body b < body a → mind b < mind a) :=
  ⟨(ii13 a b).mp, (ii13 b a).mp⟩

/-- P12: imagining what helps the body raises the mind's power (P11), and the
mind endeavours after what raises it. The second premise is where persisting
becomes gaining (see `p12_needs_more`). -/
theorem p12 {T : Type} (helps raises endeavoursToImagine : T → Prop)
    (p11 : ∀ x, helps x → raises x) (p6 : ∀ x, raises x → endeavoursToImagine x) :
    ∀ x, helps x → endeavoursToImagine x :=
  fun x h => p6 x (p11 x h)

/-- P13: imagining what hinders, the mind endeavours to recall what excludes it:
the hindrance lasts until something excluding the thing is imagined (II, P17),
and the mind endeavours after what ends a hindrance (P9, P12). -/
theorem p13 {T : Type} (hinders : T → Prop)
    (excludes relieves endeavoursToRecall : T → T → Prop)
    (ii17 : ∀ x y, excludes y x → relieves y x)
    (p9 : ∀ x y, hinders x → relieves y x → endeavoursToRecall y x)
    {x y : T} (h : hinders x) (e : excludes y x) : endeavoursToRecall y x :=
  p9 x y h (ii17 x y e)

end Spinoza.E3
