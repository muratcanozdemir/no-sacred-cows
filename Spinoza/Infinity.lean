/-! P16: what in the definition of God makes anything follow?

The demonstration (Elwes) infers "an infinite number of things in infinite
ways", glossed as "all things which can fall within the sphere of infinite
intellect", from God's having infinitely many attributes. "Infinitely many" and
"all" come apart here. -/

namespace Spinoza

structure Expression where
  Attr : Type
  Mode : Type
  /-- `under m a`: m is a mode of attribute a. -/
  under : Mode → Attr → Prop
  /-- m follows from God's nature. Primitive: D6 says nothing about it. -/
  follows : Mode → Prop
  /-- m falls within the sphere of an infinite intellect. -/
  conceivable : Mode → Prop

def Infinitely {α : Type} (S : α → Prop) : Prop :=
  ∃ f : Nat → α, (∀ i j, f i = f j → i = j) ∧ ∀ n, S (f n)

variable (E : Expression)

/-- D6: God has infinitely many attributes. -/
def InfiniteAttributes : Prop := Infinitely (fun _ : E.Attr => True)

/-- The bridge D6 does not supply: something follows under each attribute. -/
def EachAttributeYields : Prop := ∀ a, ∃ m, E.follows m ∧ E.under m a

/-- No mode belongs to two attributes. -/
def AttributeDisjoint : Prop := ∀ m a b, E.under m a → E.under m b → a = b

/-- The "that is" clause of P16. -/
def Totality : Prop := ∀ m, E.conceivable m → E.follows m

variable {E : Expression}

/-- With the two added premises, infinitely many modes follow. -/
theorem p16_infinitely (inf : InfiniteAttributes E) (y : EachAttributeYields E)
    (d : AttributeDisjoint E) : Infinitely E.follows := by
  obtain ⟨f, finj, _⟩ := inf
  let g := fun n => Classical.choose (y (f n))
  have hg : ∀ n, E.follows (g n) ∧ E.under (g n) (f n) :=
    fun n => Classical.choose_spec (y (f n))
  refine ⟨g, fun i j h => finj i j ?_, fun n => (hg n).1⟩
  have hj := (hg j).2
  rw [← h] at hj
  exact d (g i) (f i) (f j) (hg i).2 hj

/-! ### What each premise is for -/

/-- D6 alone: infinitely many attributes and nothing follows. -/
def barren : Expression where
  Attr := Nat
  Mode := Nat
  under := fun m a => m = a
  follows := fun _ => False
  conceivable := fun _ => True

theorem definition_alone :
    InfiniteAttributes barren ∧ AttributeDisjoint barren ∧ ¬ ∃ m, barren.follows m :=
  ⟨⟨fun n => n, fun _ _ h => h, fun _ => trivial⟩,
   fun _ _ _ ha hb => ha.symm.trans hb, fun ⟨_, h⟩ => h⟩

/-- One and the same mode under every attribute (compare II, P7, note). -/
def oneMode : Expression where
  Attr := Nat
  Mode := Unit
  under := fun _ _ => True
  follows := fun _ => True
  conceivable := fun _ => True

theorem shared_mode_not_infinite :
    InfiniteAttributes oneMode ∧ EachAttributeYields oneMode ∧
    ¬ Infinitely oneMode.follows :=
  ⟨⟨fun n => n, fun _ _ h => h, fun _ => trivial⟩,
   fun _ => ⟨(), trivial, trivial⟩,
   fun ⟨_, inj, _⟩ => Nat.zero_ne_one (inj 0 1 rfl)⟩

/-- Under each attribute two conceivable modes, of which only one follows. -/
def half : Expression where
  Attr := Nat
  Mode := Nat × Bool
  under := fun m a => m.1 = a
  follows := fun m => m.2 = true
  conceivable := fun _ => True

/-- "Infinitely many" does not give "all that can be conceived". -/
theorem infinitely_not_all :
    InfiniteAttributes half ∧ EachAttributeYields half ∧ AttributeDisjoint half ∧
    Infinitely half.follows ∧ ¬ Totality half := by
  have inf : InfiniteAttributes half := ⟨fun n => n, fun _ _ h => h, fun _ => trivial⟩
  have y : EachAttributeYields half := fun a => ⟨(a, true), rfl, rfl⟩
  have d : AttributeDisjoint half := fun _ _ _ ha hb => ha.symm.trans hb
  exact ⟨inf, y, d, p16_infinitely inf y d,
    fun h => Bool.noConfusion (h (0, false) trivial)⟩

end Spinoza
