/-! II.xxvii.1-4 (Gutenberg numbering): place, time, kind and beginnings.

A history says which thing is where, when. Time is counted in whole steps, which
Locke does not say; nothing below turns on the steps being of any size. -/

namespace Locke

structure History (Thing Kind Place : Type) where
  kind : Thing → Kind
  occ : Thing → Nat → Place → Prop

namespace History
variable {Thing Kind Place : Type} (h : History Thing Kind Place)

/-- "Whatever exists anywhere at any time, excludes all of the same kind." -/
def Exclusion : Prop :=
  ∀ x y t p, h.kind x = h.kind y → h.occ x t p → h.occ y t p → x = y

def Exists' (x : Thing) (t : Nat) : Prop := ∃ p, h.occ x t p

/-- It exists at `t` and did not exist the step before. -/
def Begins (x : Thing) (t : Nat) : Prop :=
  h.Exists' x t ∧ ∀ s, s + 1 = t → ¬ h.Exists' x s

/-- No gaps. Locke does not state it here. -/
def Unbroken (x : Thing) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → h.Exists' x a → h.Exists' x c → h.Exists' x b

/-- "Nor two things one beginning": this much exclusion gives. -/
theorem not_two_things_one_beginning (ex : h.Exclusion) {x y t p}
    (k : h.kind x = h.kind y) (hx : h.occ x t p) (hy : h.occ y t p)
    (_ : h.Begins x t) (_ : h.Begins y t) : x = y :=
  ex x y t p k hx hy

private theorem no_later_beginning {x : Thing} (u : h.Unbroken x) {a b : Nat}
    (ha : h.Exists' x a) (hb : h.Begins x b) (hab : a < b) : False := by
  have hs : h.Exists' x (b - 1) := u a (b - 1) b (by omega) (by omega) ha hb.1
  exact hb.2 (b - 1) (by omega) hs

/-- "One thing cannot have two beginnings of existence": given no gaps. -/
theorem one_beginning_if_unbroken {x : Thing} (u : h.Unbroken x) {a b : Nat}
    (ha : h.Begins x a) (hb : h.Begins x b) : a = b := by
  rcases Nat.lt_trichotomy a b with l | e | l
  · exact (h.no_later_beginning u ha.1 hb l).elim
  · exact e
  · exact (h.no_later_beginning u hb.1 ha l).elim

/-- §3: what perishes the moment it begins, and has no gaps, is at one time only.
This is Locke's case of motions and thoughts. -/
theorem momentary_at_one_time {x : Thing} (u : h.Unbroken x)
    (m : ∀ t, h.Exists' x t → ¬ h.Exists' x (t + 1)) {a b : Nat}
    (ha : h.Exists' x a) (hb : h.Exists' x b) : a = b := by
  have key : ∀ a b, h.Exists' x a → h.Exists' x b → a < b → False := by
    intro a b ha hb l
    exact m a ha (u a (a + 1) b (by omega) (by omega) ha hb)
  rcases Nat.lt_trichotomy a b with l | e | l
  · exact (key a b ha hb l).elim
  · exact e
  · exact (key b a hb ha l).elim

end History

/-- One thing, there at even times only. -/
def intermittent : History Unit Unit Unit := ⟨fun _ => (), fun _ t _ => t % 2 = 0⟩

/-- Exclusion alone lets one thing have two beginnings. -/
theorem two_beginnings_not_excluded :
    intermittent.Exclusion ∧ intermittent.Begins () 0 ∧ intermittent.Begins () 2 := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ⟨⟨(), rfl⟩, by omega⟩, ⟨⟨(), rfl⟩, ?_⟩⟩
  intro s hs ⟨_, o⟩
  simp [intermittent] at o
  omega

/-- §3 without "no gaps": what perishes the moment it begins may still be there
again later, so perishing alone does not keep it from two times. -/
theorem momentary_needs_no_gaps :
    (∀ t, intermittent.Exists' () t → ¬ intermittent.Exists' () (t + 1)) ∧
      intermittent.Exists' () 0 ∧ intermittent.Exists' () 2 := by
  refine ⟨fun t ⟨_, a⟩ ⟨_, b⟩ => ?_, ⟨(), rfl⟩, ⟨(), rfl⟩⟩
  simp [intermittent] at a b
  omega

/-- One thing, everywhere at once. -/
def ubiquitous : History Unit Unit Bool := ⟨fun _ => (), fun _ _ _ => True⟩

/-- Nor does exclusion keep one thing out of two places: it limits how many
things a place holds, not how many places a thing fills. -/
theorem two_places_not_excluded :
    ubiquitous.Exclusion ∧ ubiquitous.occ () 0 true ∧ ubiquitous.occ () 0 false :=
  ⟨fun _ _ _ _ _ _ _ => rfl, trivial, trivial⟩

/-- Two bodies of one kind in one place. -/
def interpenetrating : History Bool Unit Unit := ⟨fun _ => (), fun _ _ _ => True⟩

/-- §2: that two bodies share a place does not by logic make them one, still less
all bodies one. Leibniz's shadows. -/
theorem sharing_a_place_is_not_identity :
    ¬ interpenetrating.Exclusion ∧ (true : Bool) ≠ false := by
  refine ⟨fun ex => ?_, by decide⟩
  exact Bool.noConfusion (ex true false 0 () rfl trivial trivial)

end Locke
