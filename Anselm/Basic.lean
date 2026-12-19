/-! Proslogion II to IV (tr. S. N. Deane), with Gaunilo and Anselm's reply.

`α` is what is in some understanding. `E x` says `x` exists in reality too, and
`G y x` that `y` is greater than `x`. Nothing here says that whatever is
quantified over exists; this follows Oppenheimer and Zalta (1991). -/

namespace Anselm
variable {α : Type} (G : α → α → Prop) (E : α → Prop)

/-- Nothing that can be conceived is greater. -/
def Unsurpassed (x : α) : Prop := ∀ y, ¬ G y x

/-- "Than which nothing greater can be conceived" picks something out: the fool
"understands what he hears" (II). -/
def Conceivable : Prop := ∃ x : α, Unsurpassed G x

/-- "If it exists in the understanding alone ... it can be conceived to exist in
reality; which is greater." -/
def RealityIsGreater : Prop := ∀ x : α, Unsurpassed G x → ¬ E x → ∃ y, G y x

/-- **Proslogion II.** Valid from the two premises. -/
theorem exists_in_reality (c : Conceivable G) (r : RealityIsGreater G E) :
    ∃ x, Unsurpassed G x ∧ E x := by
  obtain ⟨x, hx⟩ := c
  refine ⟨x, hx, Classical.byContradiction fun ne => ?_⟩
  obtain ⟨y, hy⟩ := r x hx ne
  exact hx y hy

/-- Without the premise that reality is greater, the unsurpassed need not exist. -/
theorem needs_reality_greater :
    ∃ (G : Bool → Bool → Prop) (E : Bool → Prop),
      Conceivable G ∧ ∀ x, Unsurpassed G x → ¬ E x :=
  ⟨fun _ _ => False, fun _ => False, ⟨true, fun _ h => h⟩, fun _ _ h => h⟩

/-- Without the premise that it is conceived: an endless ascent of greatness has
everything real and nothing unsurpassed. -/
theorem needs_conceivable :
    ∃ (G : Nat → Nat → Prop) (E : Nat → Prop),
      RealityIsGreater G E ∧ (∀ n, E n) ∧ ¬ Conceivable G :=
  ⟨fun m n => n < m, fun _ => True, fun _ _ ne => absurd trivial ne, fun _ => trivial,
    fun ⟨n, h⟩ => h (n + 1) (Nat.lt_succ_self n)⟩

/-- The premise about reality, given the other, says no more than that whatever
is unsurpassed exists. -/
theorem premise_is_the_conclusion :
    RealityIsGreater G E ↔ ∀ x, Unsurpassed G x → E x := by
  constructor
  · intro r x hx
    exact Classical.byContradiction fun ne =>
      let ⟨y, hy⟩ := r x hx ne
      hx y hy
  · intro h x hx ne
    exact absurd (h x hx) ne

/-! ### The description "that than which" -/

/-- Any two things are comparable or the same. Oppenheimer and Zalta's premise
for "the" one. -/
def Connected : Prop := ∀ x y : α, G x y ∨ G y x ∨ x = y

theorem unsurpassed_unique (c : Connected G) {x y : α}
    (hx : Unsurpassed G x) (hy : Unsurpassed G y) : x = y :=
  (c x y).elim (fun h => absurd h (hy x)) (fun h => h.elim (fun h => absurd h (hx y)) id)

/-- Without it there can be two. -/
theorem needs_connected :
    ∃ (G : Bool → Bool → Prop), ∃ x y, x ≠ y ∧ Unsurpassed G x ∧ Unsurpassed G y :=
  ⟨fun _ _ => False, true, false, by decide, fun _ h => h, fun _ h => h⟩

/-! ### Gaunilo's island -/

/-- The argument for any kind `K`: the most excellent of lands. -/
theorem parody (K : α → Prop)
    (c : ∃ x, K x ∧ ∀ y, K y → ¬ G y x)
    (r : ∀ x, K x → (∀ y, K y → ¬ G y x) → ¬ E x → ∃ y, K y ∧ G y x) :
    ∃ x, K x ∧ E x := by
  obtain ⟨x, k, hx⟩ := c
  refine ⟨x, k, Classical.byContradiction fun ne => ?_⟩
  obtain ⟨y, ky, hy⟩ := r x k hx ne
  exact hx y ky hy

/-- Anselm's two premises do not give the island's. What is greater than an
unreal island may be real without being an island, so the parody needs that the
improvement stays in the kind. -/
theorem parody_not_from_premises :
    ∃ (G : Bool → Bool → Prop) (E K : Bool → Prop),
      Conceivable G ∧ RealityIsGreater G E ∧
      (∃ x, K x ∧ ∀ y, K y → ¬ G y x) ∧ ¬ ∃ x, K x ∧ E x := by
  -- `true` is real and greatest; `false` is the lost island
  refine ⟨fun y x => y = true ∧ x = false, fun x => x = true, fun x => x = false,
    ⟨true, fun _ h => by simp at h⟩, ?_, ⟨false, rfl, fun y ky h => ?_⟩, ?_⟩
  · intro x hx ne
    cases x with
    | true => exact absurd rfl ne
    | false => exact absurd ⟨rfl, rfl⟩ (hx true)
  · rw [ky] at h; exact Bool.noConfusion h.1
  · intro ⟨x, k, e⟩
    rw [k] at e; exact Bool.noConfusion e

/-- And if it does, the island is itself a being than which nothing greater can
be conceived: the premise that would give Gaunilo his island gives him a second
claimant to Anselm's description. -/
theorem closed_kind_is_unsurpassed (K : α → Prop)
    (closed : ∀ x y, K x → G y x → K y) (x : α) (k : K x)
    (best : ∀ y, K y → ¬ G y x) : Unsurpassed G x :=
  fun y h => best y (closed x y k h) h

/-! ### Proslogion III: cannot be conceived not to exist -/

/-- `N x`: `x` can be conceived not to exist. Anselm: a being which cannot be so
conceived is greater than one which can, and such a being can be conceived. -/
theorem cannot_be_conceived_not (N : α → Prop) (c : Conceivable G)
    (greater : ∀ x, Unsurpassed G x → N x → ∃ y, G y x) :
    ∃ x, Unsurpassed G x ∧ ¬ N x := by
  obtain ⟨x, hx⟩ := c
  exact ⟨x, hx, fun n => let ⟨y, hy⟩ := greater x hx n; hx y hy⟩

/-- III gives II, if what does not exist can be conceived not to. -/
theorem third_gives_second (N : α → Prop) (c : Conceivable G)
    (greater : ∀ x, Unsurpassed G x → N x → ∃ y, G y x)
    (unreal : ∀ x, ¬ E x → N x) : ∃ x, Unsurpassed G x ∧ E x := by
  obtain ⟨x, hx, hn⟩ := cannot_be_conceived_not G N c greater
  exact ⟨x, hx, Classical.byContradiction fun ne => hn (unreal x ne)⟩

/-! ### The reply: the argument from beginnings

Reply I: what "can be conceived to exist, and does not exist, can be conceived
to exist through a beginning", and that than which nothing greater can be
conceived cannot be conceived except as without beginning. -/

/-- `P x`: `x` can be conceived to exist. `B x`: `x` can be conceived to exist
with a beginning. -/
theorem reply_one (P B : α → Prop) (c : ∃ x, Unsurpassed G x ∧ P x)
    (begins : ∀ x, P x → ¬ E x → B x)
    (eternal : ∀ x, Unsurpassed G x → ¬ B x) : ∃ x, Unsurpassed G x ∧ E x := by
  obtain ⟨x, hx, p⟩ := c
  exact ⟨x, hx, Classical.byContradiction fun ne => eternal x hx (begins x p ne)⟩

/-- This route never compares the unreal with the real: it goes through with no
greatness between them at all. -/
theorem reply_one_without_comparison :
    ∃ (G : Bool → Bool → Prop) (E P B : Bool → Prop),
      (∃ x, Unsurpassed G x ∧ P x) ∧ (∀ x, P x → ¬ E x → B x) ∧
      (∀ x, Unsurpassed G x → ¬ B x) ∧ ∀ x y, ¬ G x y :=
  ⟨fun _ _ => False, fun _ => True, fun _ => True, fun _ => False,
    ⟨true, fun _ h => h, trivial⟩, fun _ _ ne => ne trivial, fun _ _ h => h,
    fun _ _ h => h⟩

/-- It does need the premise about beginnings: what can be conceived to exist,
and is never conceived to begin, may still not exist. -/
theorem reply_needs_beginnings :
    ∃ (G : Unit → Unit → Prop) (E P B : Unit → Prop),
      (∃ x, Unsurpassed G x ∧ P x) ∧ (∀ x, Unsurpassed G x → ¬ B x) ∧
      ¬ ∃ x, E x :=
  ⟨fun _ _ => False, fun _ => False, fun _ => True, fun _ => False,
    ⟨(), fun _ h => h, trivial⟩, fun _ _ h => h, fun ⟨_, h⟩ => h⟩

/-! ### Which quantifier the fool grants

Lewis (1970): the premises are plausible or the argument valid, not both. Read
"can be conceived" by points of view `w`, `here` being reality. -/

section Lewis
variable {W : Type} (here : W) (e : W → α → Prop) (g : α → W → Nat)

/-- Nothing, however conceived, is greater than `x` as it actually is. -/
def ActuallyUnsurpassed (x : α) : Prop := ∀ w y, g y w ≤ g x here

/-- It is greater, anyway, to exist: what exists where conceived is greater
there than it is in reality if it does not exist in reality. -/
def ExistingIsMore : Prop := ∀ x w, e w x → ¬ e here x → g x here < g x w

theorem actual_reading (x : α) (u : ActuallyUnsurpassed here g x)
    (possible : ∃ w, e w x) (more : ExistingIsMore here e g) : e here x := by
  obtain ⟨w, hw⟩ := possible
  exact Classical.byContradiction fun ne =>
    absurd (more x w hw ne) (Nat.not_lt.mpr (u w x))

/-- On the other reading, where nothing exceeds it as conceived somewhere, the
same premises leave it unreal. -/
theorem conceived_reading_needs_actuality :
    ∃ (e : Bool → Unit → Prop) (g : Unit → Bool → Nat),
      (∃ w, e w () ∧ ∀ v y, g y v ≤ g () w) ∧ ExistingIsMore true e g ∧
      ¬ e true () := by
  refine ⟨fun w _ => w = false, fun _ w => if w then 0 else 1,
    ⟨false, rfl, fun v _ => by cases v <;> simp⟩, ?_, by decide⟩
  intro _ w h _
  subst h; simp

end Lewis

end Anselm
