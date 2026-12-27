import Kant.Basic

/-! The second Section from the formula of humanity to its end: autonomy, the
kingdom of ends, the unity of the formulas, and heteronomy. -/

namespace Kant.K2

/-- §II ¶94-95. If the principle holds for every rational being and each is
an end as one for whom it holds as its own, each is to be regarded as giving it. -/
theorem a29 {B L : Type} (binds gives : B → L → Prop) (l : L) (all : ∀ b, binds b l)
    (autonomy : ∀ b l, binds b l → gives b l) : ∀ b, gives b l :=
  fun b => autonomy b l (all b)

/-- Being bound by a law everyone is bound by is not the same as giving it. -/
theorem a29_needs_autonomy :
    ∃ binds gives : Bool → Prop, (∀ b, binds b) ∧ ¬ ∀ b, gives b :=
  ⟨fun _ => True, fun b => b = true, fun _ => trivial, fun h => Bool.false_ne_true (h false)⟩

/-- §II ¶96-97. If whatever rests on an interest needs a further law to limit that
interest, a highest law rests on none. -/
theorem a30 {L : Type} (interested : L → Prop) (limits : L → L → Prop) (highest : L → Prop)
    (needs : ∀ l, interested l → ∃ k, limits k l) (top : ∀ l, highest l → ∀ k, ¬ limits k l)
    (l : L) (h : highest l) : ¬ interested l :=
  fun i => (needs l i).elim fun k r => top l h k r

/-- §II ¶99. A law one is under only through an interest binds only those who
have the interest, so it is no unconditional command. -/
theorem a31 {B : Type} (interest binds : B → Prop) (through : ∀ b, binds b → interest b)
    (without : ∃ b, ¬ interest b) : ¬ ∀ b, binds b :=
  fun h => without.elim fun b n => n (through b (h b))

/-- §II ¶101-102. Laws that are each possible are possible together, as a kingdom
needs. -/
def Kingdom {W : Type} (laws : List (W → Prop)) : Prop := ∃ w, ∀ l ∈ laws, l w

theorem a32_refutes_union :
    ∃ laws : List (Bool → Prop), (∀ l ∈ laws, ∃ w, l w) ∧ ¬ Kingdom laws := by
  refine ⟨[fun w => w = true, fun w => w = false], fun l h => ?_, fun ⟨w, h⟩ => ?_⟩
  · simp at h
    rcases h with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · have a := h (fun w => w = true) (by simp)
    have b := h (fun w => w = false) (by simp)
    exact Bool.noConfusion (a.symm.trans b)

/-- If one world answers to all the laws, any of them that are taken together
form a system. -/
theorem a32_needs_joint {W : Type} (laws : List (W → Prop)) (w : W) (ideal : ∀ l ∈ laws, l w) :
    Kingdom laws := ⟨w, ideal⟩

/-- §II ¶103-104. A sovereign is a member subject to no one's will, and a being
with wants is subject to something. -/
theorem a33 {B : Type} (wants subject sovereign : B → Prop) (defn : ∀ b, sovereign b → ¬ subject b)
    (needy : ∀ b, wants b → subject b) (b : B) (w : wants b) : ¬ sovereign b :=
  fun s => defn b s (needy b w)

/-- §II ¶106. Duty rests on the relation of rational beings and on no feeling:
if it does not vary with feeling, it is a function of the relation alone. -/
theorem a34 {R F D : Type} (duty : R → F → D) (some_ : F) (same : ∀ r f g, duty r f = duty r g) :
    ∃ ofRelation : R → D, ∀ r f, duty r f = ofRelation r :=
  ⟨fun r => duty r some_, fun r f => same r f some_⟩

/-- §II ¶107-108. What has a dignity has no equivalent; what has a price has one; so
nothing has both. -/
theorem a35 {T : Type} (price : T → Nat → Prop) (dignity : T → Prop)
    (none : ∀ t, dignity t → ¬ ∃ p, price t p) (t : T) (p : Nat) (d : dignity t) : ¬ price t p :=
  fun h => none t d ⟨p, h⟩

/-- §II ¶109-110. One who is an end in itself has dignity, and cannot be one without
morality. So morality has dignity, if dignity passes to what the dignified cannot
be without. -/
theorem a36 {T : Type} (requires : T → T → Prop) (isEnd dignity : T → Prop)
    (ends : ∀ p, isEnd p → dignity p)
    (passes : ∀ p c, requires p c → dignity p → dignity c) (person morality : T)
    (end_ : isEnd person) (condition : requires person morality) : dignity morality :=
  passes _ _ condition (ends _ end_)

/-- A condition of something priceless need not be priceless: air is a condition
of every end there is for us. -/
theorem a36_needs_inheritance :
    ∃ (conditionOf : Bool → Bool → Prop) (dignity : Bool → Prop),
      conditionOf false true ∧ dignity true ∧ ¬ dignity false :=
  ⟨fun _ _ => True, fun b => b = true, trivial, rfl, Bool.false_ne_true⟩

/-- A way of acting: what law it could be, and whether it treats someone as a mere
means. -/
structure Way where
  maxim : Maxim Bool
  usesMerely : Prop

/-- Killing from hatred: it works as my solitary act, nothing stops it being done
by all, and it uses its victim merely. -/
def hatred : Way := ⟨suicide Bool, True⟩

/-- §II ¶111-114. The formulas are one law. On the readings of the first that ask
only whether the act could still be done, or would still work, they are not: a
maxim of killing from hatred passes both and uses a person merely as a means. -/
theorem a37_refutes_equivalence :
    ∃ w : Way, w.usesMerely ∧ ¬ Inconceivable w.maxim everyone ∧ ¬ SelfDefeating w.maxim everyone true :=
  ⟨hatred, trivial, fun h => h trivial, fun h => h trivial⟩

/-- If a will must will that no one be used merely, a test of willing condemns
whatever the formula of humanity does. -/
theorem a37_needs_end {M : Type} (mereMeans willable : M → Prop)
    (end_ : ∀ m, willable m → ¬ mereMeans m) (m : M) (h : mereMeans m) : ¬ willable m :=
  fun w => end_ m w h

/-- §II ¶115. A will that acts from duty is a good will; one whose maxim passes the
test need not act from duty. So passing is not enough. -/
theorem a38_refutes_sufficiency :
    ∃ (passes good : Bool → Prop), (∀ w, good w → passes w) ∧ ∃ w, passes w ∧ ¬ good w :=
  ⟨fun _ => True, fun w => w = true, fun _ _ => trivial, false, trivial, Bool.false_ne_true⟩

/-- What the text does give: a good will's maxims pass. -/
theorem a38 {W : Type} (passes good : W → Prop) (law : ∀ w, good w → passes w) (w : W)
    (fails : ¬ passes w) : ¬ good w := fun g => fails (law w g)

/-- §II ¶116. An end that is not to be produced but never to be acted against
limits every other end. -/
theorem a39 {Act : Type} (against permitted : Act → Prop) (limit : ∀ a, permitted a → ¬ against a)
    (a : Act) (h : against a) : ¬ permitted a := fun p => limit a p h

/-- §II ¶117. A kingdom of ends would be real if the canon were universally
followed; one follower cannot count on the rest. -/
theorem a40 {B : Type} (follows_ : B → Prop) (real : Prop) (iff_ : real ↔ ∀ b, follows_ b)
    (me other : B) (mine : follows_ me) (not_ : ¬ follows_ other) : follows_ me ∧ ¬ real :=
  ⟨mine, fun r => not_ (iff_.1 r other)⟩

/-- §II ¶120-127. If the will takes its law from an object, the law says:
do this if you want that. So it commands conditionally. -/
theorem a41 {S : Type} (wants binds : S → Prop) (fromObject : ∀ s, binds s ↔ wants s)
    (someone : ∃ s, ¬ wants s) : ¬ ∀ s, binds s :=
  fun h => someone.elim fun s n => n ((fromObject s).1 (h s))

/-- §II ¶122-123. A law resting on a feature that could have been otherwise is not
necessary. -/
theorem a42 {World : Type} (law feature : World → Prop) (rests : ∀ w, law w → feature w)
    (contingent : ∃ w, ¬ feature w) : ¬ ∀ w, law w :=
  fun h => contingent.elim fun w n => n (rests w (h w))

/-- §II ¶124. If moral excellence is perfection, and that perfection can only be
told apart as the moral one, the two accounts fix neither: more than one pair of
meanings satisfies both. -/
theorem a43 {T : Type} (t : T) :
    ∃ moral perfect moral' perfect' : T → Prop,
      (∀ x, moral x ↔ perfect x) ∧ (∀ x, moral' x ↔ perfect' x) ∧ ¬ ∀ x, moral x ↔ moral' x :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun h => (h t).1 trivial⟩

/-- §II ¶128. The section shows that if morality is real, autonomy is its
principle, and not that it is real. -/
theorem a44 : ∃ real autonomy : Prop, (real → autonomy) ∧ ¬ real :=
  ⟨False, False, id, id⟩

end Kant.K2
