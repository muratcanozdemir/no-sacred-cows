/-
  Treatise 1.4.4, "Of the modern philosophy".

  (a) The variation argument against secondary qualities.
  (b) The circle motion → extension → solidity → bodies, and what breaks it.

  Text: Treatise, ed. Selby-Bigge, 1.4.4; Project Gutenberg #4705.
-/
namespace Hume.Mo

/-! ### (a) Variation -/

/-- One object, one sense. `quality` is the single quality of that sense the
object has at a time ("the same object cannot, at the same time, be endowed
with different qualities of the same sense"). `resembles i q` says that the
impression `i` resembles the quality `q`. -/
structure Sense (Imp Qual : Type) where
  quality : Qual
  resembles : Imp → Qual → Prop
  /-- "the same quality cannot resemble impressions entirely different" -/
  one_image : ∀ {i j q}, resembles i q → resembles j q → i = j

/-- If the impressions vary while the object stays the same, at most one of
the variants has an archetype in the object. -/
theorem variants_cannot_all_resemble {Imp Qual : Type} (s : Sense Imp Qual)
    {i j : Imp} (hne : i ≠ j) :
    ¬ (s.resembles i s.quality ∧ s.resembles j s.quality) :=
  fun ⟨hi, hj⟩ => hne (s.one_image hi hj)

/-- "From like effects we presume like causes": whether an impression has an
archetype depends only on its kind, since impressions of one kind differ in
nothing the mind can see. -/
def ByKind {Imp Kind : Type} (kind : Imp → Kind) (P : Imp → Prop) : Prop :=
  ∀ i j, kind i = kind j → (P i ↔ P j)

/-- Together: if two impressions of one kind vary against each other, and
having an archetype goes by kind, then neither has one. The step from "not
all" to "none" is the premise `ByKind`, which Hume states as a presumption and
which a defender of the primary/secondary line must refuse (they treat
"resembling" as a difference of kind). -/
theorem no_archetype_for_the_kind {Imp Qual Kind : Type} (s : Sense Imp Qual)
    (kind : Imp → Kind) (h : ByKind kind (fun i => s.resembles i s.quality))
    {i j : Imp} (hne : i ≠ j) (hk : kind i = kind j) :
    ¬ s.resembles i s.quality ∧ ¬ s.resembles j s.quality := by
  constructor
  · intro hi
    exact variants_cannot_all_resemble s hne ⟨hi, (h i j hk).1 hi⟩
  · intro hj
    exact variants_cannot_all_resemble s hne ⟨(h i j hk).2 hj, hj⟩

/-! ### (b) The circle of primary qualities -/

inductive Q | colour | motion | extension | solidity
  deriving DecidableEq

/-- What each idea needs before it can be conceived, on Hume's reading. A
`List` of requirements; the idea is intelligible once all are. -/
abbrev Needs := Q → List Q

/-- Intelligibility: an idea is intelligible if every idea it needs is. An idea
that needs nothing is a base. This is the least such set, so a circle with no
base is empty. -/
inductive Clear (needs : Needs) : Q → Prop
  | mk {q} : (∀ r, r ∈ needs q → Clear needs r) → Clear needs q

/-- Hume's dependencies once colour is excluded from real existence:
motion needs a body moving, which resolves into extension; extension must be
composed of parts "endowed with colour or solidity"; solidity needs bodies,
which are extended. Colour is excluded, so it is not offered as a way out. -/
def noColour : Needs
  | .colour => [.colour]            -- excluded: it needs itself, never available
  | .motion => [.extension]
  | .extension => [.solidity]
  | .solidity => [.extension]

/-- The same, but extension may be coloured. Colour is a base. -/
def withColour : Needs
  | .colour => []
  | .motion => [.extension]
  | .extension => [.colour]
  | .solidity => [.extension]

/-- Nothing is clear once colour is excluded: every derivation is finite and
each ends by returning to an idea already under way. -/
theorem nothing_clear_without_colour : ∀ q, ¬ Clear noColour q := by
  intro q h
  induction h with
  | @mk q _ ih =>
    cases q
    · exact ih .colour (by simp [noColour])
    · exact ih .extension (by simp [noColour])
    · exact ih .solidity (by simp [noColour])
    · exact ih .extension (by simp [noColour])

/-- Allow extension to be coloured and the circle has a base: all four ideas
are clear. So the argument is exactly as strong as the exclusion of colour,
which rests on 1.4.4's variation argument, not on the circle. -/
theorem all_clear_with_colour : ∀ q, Clear withColour q := by
  have hc : Clear withColour .colour := .mk (by simp [withColour])
  have he : Clear withColour .extension := .mk (by
    intro r hr; simp [withColour] at hr; subst hr; exact hc)
  intro q
  cases q
  · exact hc
  · exact .mk (by intro r hr; simp [withColour] at hr; subst hr; exact he)
  · exact he
  · exact .mk (by intro r hr; simp [withColour] at hr; subst hr; exact he)

/-- Hume's own reply to the retort "extension is coloured": his argument also
calls that "a false idea", because colour is one of the qualities that varies
(part (a)). The two parts together: variation removes colour, and without it
no primary quality is clear. -/
theorem variation_then_circle : (∀ q, ¬ Clear noColour q) := nothing_clear_without_colour

end Hume.Mo
