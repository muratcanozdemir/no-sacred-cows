/-! Part III, propositions 1 to 13: activity, self-destruction and endeavour.
Checked against the Elwes translation. -/

namespace Spinoza

/-! ### P1 and P3: activity and adequate ideas -/

/-- `from_ i e`: effect e follows from idea i. The mind is the adequate cause of
e when every idea e follows from is adequate in it. -/
def Active {Idea Effect : Type} (adequate : Idea → Prop)
    (from_ : Idea → Effect → Prop) (e : Effect) : Prop :=
  (∃ i, from_ i e) ∧ ∀ i, from_ i e → adequate i

/-- Each effect follows from one idea only. The demonstration of P3 says "either
from an adequate or from an inadequate idea". -/
def OneSource {Idea Effect : Type} (from_ : Idea → Effect → Prop) : Prop :=
  ∀ i j e, from_ i e → from_ j e → i = j

/-- I, P36 (every idea has an effect), and one idea to an effect. That the mind
has ideas of both kinds is taken from II, P40, note. -/
theorem e3p1 {Idea Effect : Type} (adequate : Idea → Prop)
    (from_ : Idea → Effect → Prop) (p36 : ∀ i, ∃ e, from_ i e)
    (one : OneSource from_) {i j : Idea} (hi : adequate i) (hj : ¬ adequate j) :
    (∃ e, Active adequate from_ e) ∧
      ∃ e, from_ j e ∧ ¬ Active adequate from_ e :=
  let ⟨e, he⟩ := p36 i
  let ⟨f, hf⟩ := p36 j
  ⟨⟨e, ⟨i, he⟩, fun k hk => one k i e hk he ▸ hi⟩,
   f, hf, fun h => hj (h.2 j hf)⟩

/-- P3, second half: a passive state depends on inadequate ideas only. -/
theorem e3p3_passive {Idea Effect : Type} (adequate : Idea → Prop)
    (from_ : Idea → Effect → Prop) (one : OneSource from_) {e : Effect}
    (passive : ¬ Active adequate from_ e) {i : Idea} (h : from_ i e) :
    ¬ adequate i :=
  fun hi => passive ⟨⟨i, h⟩, fun k hk => one k i e hk h ▸ hi⟩

/-- An effect of an adequate and an inadequate idea together is passive, but
does not depend on inadequate ideas only. -/
theorem e3p3_needs_one_source :
    ∃ (adequate : Bool → Prop) (from_ : Bool → Unit → Prop),
      ¬ Active adequate from_ () ∧ ∃ i, from_ i () ∧ adequate i :=
  ⟨(· = true), fun _ _ => True,
   fun h => Bool.noConfusion (h.2 false trivial), true, trivial, rfl⟩

/-! ### P4, P6 and P8: self-destruction -/

/-- A thing left to itself. `next s` is the state that follows s with no external
cause acting; `none` means the thing is gone. -/
structure Alone where
  State : Type
  start : State
  next : State → Option State

def Alone.at_ (a : Alone) : Nat → Option a.State
  | 0 => some a.start
  | n + 1 => (a.at_ n).bind a.next

/-- P4 and the inertial reading of P6 and P8: with nothing external acting, the
thing is there at every later time. -/
def Persists (a : Alone) : Prop := ∀ n, (a.at_ n).isSome

/-- "The definition affirms the essence and does not negate it", read as: the
definition is satisfiable and holds of the thing as given. -/
def Affirms (a : Alone) (essence : a.State → Prop) : Prop := essence a.start

/-- A candle: its definition holds of it now, and it burns out by itself. -/
def candle : Alone where
  State := Nat
  start := 1
  next := fun n => match n with | 0 => none | k + 1 => some k

theorem candle_affirms_and_ends :
    Affirms candle (fun _ => True) ∧ ¬ Persists candle :=
  ⟨trivial, fun h => Bool.noConfusion (h 2)⟩

/-- P4 follows if the definition must go on holding in every state the thing
reaches by itself, and reaches one. That premise is most of P4. -/
theorem p4_of_invariant (a : Alone) (essence : a.State → Prop)
    (now : essence a.start)
    (kept : ∀ s, essence s → ∃ t, a.next s = some t ∧ essence t) :
    Persists a := by
  have h : ∀ n, ∃ s, a.at_ n = some s ∧ essence s := by
    intro n
    induction n with
    | zero => exact ⟨a.start, rfl, now⟩
    | succ n ih =>
      obtain ⟨s, hs, es⟩ := ih
      obtain ⟨t, ht, et⟩ := kept s es
      exact ⟨t, by simp [Alone.at_, hs, ht], et⟩
  intro n
  obtain ⟨s, hs, _⟩ := h n
  simp [hs]

/-! ### P5: contraries in one subject -/

/-- If whatever a part of x destroys counts as destroyed by x itself, P4 keeps
destroyers of x out of x. -/
theorem e3p5 {T : Type} (partOf destroys : T → T → Prop)
    (p4 : ∀ x, ¬ destroys x x)
    (by_part : ∀ a b x, partOf a x → partOf b x → destroys a b → destroys x x)
    {a b x : T} (ha : partOf a x) (hb : partOf b x) : ¬ destroys a b :=
  fun h => p4 x (by_part a b x ha hb h)

/-! ### P6: from not destroying oneself to resisting -/

/-- `does f`: y does f. `harms f`: doing f destroys y. `wards f`: doing f would
keep y safe from a threat. -/
structure Conduct where
  Act : Type
  does : Act → Prop
  harms : Act → Prop
  wards : Act → Prop

/-- What P4 supports: if y does it, it does not destroy y. -/
def NoSelfHarm (c : Conduct) : Prop := ∀ f, c.does f → ¬ c.harms f

/-- What the later propositions use: if it would protect y, y does it. -/
def Resists (c : Conduct) : Prop := ∀ f, c.wards f → c.does f

/-- Bennett's point: the second does not follow from the first. A thing that
does nothing never harms itself. -/
theorem p6_not_from_p4 : ∃ c : Conduct, NoSelfHarm c ∧ ¬ Resists c :=
  ⟨⟨Unit, fun _ => False, fun _ => False, fun _ => True⟩,
   fun _ h => h.elim, fun r => r () trivial⟩

/-! ### P11: power of body and of thought -/

/-- A one-to-one correlation preserving causes both ways says nothing about which
states are more powerful. II, P7, which the demonstration cites first, is not
enough alone; II, P13, note states the proportion of powers (see `E3.p11`). -/
theorem p11_needs_power_preserved :
    ∃ (causes : Bool → Bool → Prop) (body mind : Bool → Nat) (idea : Bool → Bool),
      (∀ x y, causes x y ↔ causes (idea x) (idea y)) ∧
      body false < body true ∧ mind (idea true) < mind (idea false) :=
  ⟨fun _ _ => False, fun b => if b then 1 else 0, fun b => if b then 0 else 1, id,
   fun _ _ => Iff.rfl, by decide, by decide⟩

/-! ### P12 and P13: from persisting to gaining power -/

/-- A thing that always takes the weaker of two options still persists. So P12
needs more than P6 in its inertial reading. -/
theorem p12_needs_more :
    ∃ (a : Alone) (power : a.State → Nat) (better : a.State),
      Persists a ∧ ∀ n s, a.at_ n = some s → power s < power better := by
  let a : Alone := ⟨Bool, false, fun _ => some false⟩
  have h : ∀ n, a.at_ n = some false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Alone.at_, ih]; rfl
  refine ⟨a, fun b : Bool => if b then 1 else 0, true,
    fun n => by simp [h n], fun n s e => ?_⟩
  rw [h n] at e
  cases e
  exact Nat.zero_lt_one

end Spinoza
