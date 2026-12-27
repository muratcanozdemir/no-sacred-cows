/-! Samuel Clarke, *A Demonstration of the Being and Attributes of God* (1705),
propositions I, II, III and VII.

`d y x`: `x` depends on `y` for its existence. A being is independent if it
depends on nothing. -/

namespace Clarke
variable {α : Type} (d : α → α → Prop)

def Independent (x : α) : Prop := ∀ y, ¬ d y x

/-! ### I. Something has existed from eternity -/

/-- "Since something now is, it is evident that something always was": nothing
comes from nothing, moment to moment. `ex x t` at time `t`, earlier and later. -/
def NothingFromNothing {T : Type} (ex : α → Int → T) (at_ : T → Prop) : Prop :=
  ∀ x t, at_ (ex x t) → ∃ y, at_ (ex y (t - 1))

theorem something_always (ex : α → Int → Prop)
    (n : NothingFromNothing ex id) (x : α) (now : ex x 0) :
    ∀ k : Nat, ∃ y, ex y (-(k : Int)) := by
  intro k
  induction k with
  | zero => exact ⟨x, by simpa using now⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := n y _ hy
    refine ⟨z, ?_⟩
    have e : (-((k + 1 : Nat) : Int)) = -(k : Int) - 1 := by omega
    rw [e]; exact hz

/-- Something at every time is not one thing at every time. -/
theorem something_always_needs_no_eternal_thing :
    ∃ ex : Int → Int → Prop, NothingFromNothing ex id ∧ (∀ t, ∃ x, ex x t) ∧
      ¬ ∃ x, ∀ t, ex x t :=
  ⟨fun x t => x = t, fun _ t _ => ⟨t - 1, rfl⟩, fun t => ⟨t, rfl⟩,
    fun ⟨x, h⟩ => by have a : x = 0 := h 0; have b : x = 1 := h 1; omega⟩

/-! ### II. One unchangeable and independent being -/

/-- "This whole series of beings" has a reason of its existence, "either within
itself or from without", for any collection of dependent beings. -/
def SeriesHasGround : Prop :=
  (∃ x, ¬ Independent d x) →
    ∃ g, Independent d g ∧ ∀ x, ¬ Independent d x → d g x

theorem independent_exists [Nonempty α] (s : SeriesHasGround d) :
    ∃ x, Independent d x := by
  obtain ⟨x⟩ := ‹Nonempty α›
  by_cases h : Independent d x
  · exact ⟨x, h⟩
  · obtain ⟨g, hg, _⟩ := s ⟨x, h⟩
    exact ⟨g, hg⟩

/-- Every member depending on another, without end, gives no independent being:
"an infinite succession" is not contradictory by logic. -/
theorem series_needs_ground :
    ∃ d : Nat → Nat → Prop, (∀ x, ¬ d x x) ∧ (∀ x, ∃ y, d y x) ∧
      ¬ (∃ x, Independent d x) :=
  ⟨fun y x => y = x + 1, fun x h => by simp at h, fun x => ⟨x + 1, rfl⟩,
    fun ⟨x, h⟩ => h (x + 1) rfl⟩

/-- Clarke's dichotomy, one independent being or an endless succession, leaves
out that there may be several. -/
theorem one_needs_more :
    ∃ d : Bool → Bool → Prop, Independent d true ∧ Independent d false :=
  ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩

/-- And a circle: two beings that depend on each other, so that neither is
independent and no succession runs on to new members. -/
theorem or_a_circle :
    ∃ d : Bool → Bool → Prop, (∀ x, ¬ d x x) ∧ (∀ x, ∃ y, d y x) ∧ ¬ ∃ x, Independent d x :=
  ⟨fun y x => y ≠ x, fun _ h => h rfl, fun x => ⟨!x, by cases x <;> decide⟩,
    fun ⟨x, h⟩ => h (!x) (by cases x <;> decide)⟩

/-! ### "Where no part is necessary, the whole cannot be necessary" -/

section Modal
variable {W : Type} (ex : α → W → Prop)

def NecessaryBeing (x : α) : Prop := ∀ w, ex x w
/-- The series is there so long as some member is. -/
def SeriesNecessary : Prop := ∀ w, ∃ x, ex x w

/-- A series can be there in every world though no member is. -/
theorem composition_refutes_whole :
    ∃ ex : Bool → Bool → Prop, SeriesNecessary ex ∧ ∀ x, ¬ NecessaryBeing ex x :=
  ⟨fun x w => x = w, fun w => ⟨w, rfl⟩, fun x h => by
    have a := h (!x); cases x <;> simp at a⟩

/-- The second argument: "originally equally possible" that nothing should ever
have existed. With that premise the series is not necessary. -/
theorem empty_world_blocks (e : ∃ w, ∀ x, ¬ ex x w) : ¬ SeriesNecessary ex :=
  fun s => let ⟨w, h⟩ := e; let ⟨x, hx⟩ := s w; h x hx

/-! ### VII. There can be but one -/

/-- "Either might be supposed to exist alone": of two independent beings, one
could be without the other. -/
def Separable (d : α → α → Prop) : Prop :=
  ∀ x y, x ≠ y → Independent d x → Independent d y → ∃ w, ex x w ∧ ¬ ex y w

theorem only_one_necessary (d : α → α → Prop) (s : Separable ex d) (x y : α)
    (ix : Independent d x) (iy : Independent d y) (ny : NecessaryBeing ex y) :
    x = y :=
  Classical.byContradiction fun ne =>
    let ⟨w, _, h⟩ := s x y ne ix iy
    h (ny w)

/-- Without it, two necessary and independent beings. -/
theorem uniqueness_needs_separability :
    ∃ (d : Bool → Bool → Prop) (ex : Bool → Unit → Prop),
      Independent d true ∧ Independent d false ∧ (∀ x, NecessaryBeing ex x) :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ h => h, fun _ h => h, fun _ _ => trivial⟩

end Modal

/-! ### Why this series? Reasons that necessitate -/

section Reasons
variable {W : Type} (actual : W)

def Contingent (p : W → Prop) : Prop := p actual ∧ ∃ w, ¬ p w

/-- `r` is a sufficient, necessitating reason for `p`, and not `p` itself. -/
def ReasonFor (r p : W → Prop) : Prop := r actual ∧ (∀ w, r w → p w) ∧ r ≠ p

/-- Why the being acts as it does, when what it does need not have been: if the
reason is necessary, what follows is necessary. So the reason for a contingent
effect cannot be a necessary one. -/
theorem freedom_needs_unnecessitating_reason (p r : W → Prop)
    (c : Contingent actual p) (h : ReasonFor actual r p) : Contingent actual r :=
  ⟨h.1, let ⟨w, hw⟩ := c.2; ⟨w, fun a => hw (h.2.1 w a)⟩⟩

end Reasons

/-! ### III. The independent being is self-existent -/

section Ground
variable {W : Type} (ex : α → W → Prop) (d : α → α → Prop)

/-- "Whatever exists, has a cause, a reason, a ground of its existence; ...
either in the necessity of its own nature ... or in the will of some other
being." -/
def EveryGround : Prop := ∀ x, NecessaryBeing ex x ∨ ∃ y, d y x

theorem independent_is_necessary (g : EveryGround ex d) (x : α)
    (i : Independent d x) : NecessaryBeing ex x :=
  (g x).elim id (fun ⟨y, h⟩ => absurd h (i y))

/-- Without the principle an independent being may just happen to exist. -/
theorem self_existence_needs_ground :
    ∃ (d : Unit → Unit → Prop) (ex : Unit → Bool → Prop),
      Independent d () ∧ ¬ NecessaryBeing ex () :=
  ⟨fun _ _ => False, fun _ w => w = true, fun _ h => h,
    fun h => Bool.noConfusion (h false)⟩

end Ground

end Clarke
