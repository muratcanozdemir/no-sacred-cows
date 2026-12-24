import Clarke.Basic

/-! # Proposition VIII: the self-existent being is intelligent

*Demonstration* (1705), Prop. VIII, first and second arguments (read in the
early nineteenth-century reprint). First: "it is impossible that any effect should
have any perfection, which was not in the cause. For, if it had, then that
perfection would be caused by nothing; which is a plain contradiction." Second:
"nothing can ever give to another any perfection which it hath not either
actually in itself, or at least in a higher degree"; and "whatever can arise
from, or be compounded of any things, is still only those very things ... all
possible changes, compositions, or divisions of figure, are still nothing but
figure".

Reply to the objection that figure, divisibility and mobility are given by God,
who has none of them: they are "not real, proper, distinct, and positive powers,
but only negative qualities, deficiencies, or imperfections ... the effect may
easily have many imperfections ... which are not in the cause".

Two premises are needed and each is named: that the principle is restricted to
positive perfections, and that intelligence is one. -/

namespace Clarke
variable {α P : Type}

/-- `deg x p`: the degree to which `x` has `p`. -/
def Adequate (Causes : α → α → Prop) (deg : α → P → Nat) (Pos : P → Prop) : Prop :=
  ∀ x y p, Causes x y → Pos p → deg y p ≤ deg x p

/-- The original cause causes everything else. -/
def Original (Causes : α → α → Prop) (o : α) : Prop := ∀ y, y ≠ o → Causes o y

/-- Prop. VIII, first argument: whatever has a positive perfection somewhere, the
original cause has it. -/
theorem original_has_perfection {Causes : α → α → Prop} {deg : α → P → Nat}
    {Pos : P → Prop} (a : Adequate Causes deg Pos) {o y : α} (h : Original Causes o)
    {p : P} (hp : Pos p) (hy : 0 < deg y p) : 0 < deg o p := by
  by_cases e : y = o
  · subst e; exact hy
  · exact Nat.lt_of_lt_of_le hy (a o y p (h y e) hp)

/-- Applied to every property and not only the positive ones, the principle
contradicts Prop. VI. The original being has no figure ("without parts, figure,
motion"), and bodies have figure. So the restriction to positive perfections, with
figure counted a limitation, is needed and is not Clarke's to assume silently. -/
theorem adequacy_needs_restriction {Causes : α → α → Prop} {deg : α → P → Nat}
    (a : Adequate Causes deg (fun _ => True)) {o y : α} (h : Original Causes o)
    {fig : P} (nofig : deg o fig = 0) (body : 0 < deg y fig) : False := by
  have := original_has_perfection a h trivial body
  omega

/-- The restricted principle is consistent with a figureless cause of bodies. -/
theorem restricted_adequacy_allows_effect_limits :
    ∃ (Causes : Bool → Bool → Prop) (deg : Bool → Bool → Nat) (Pos : Bool → Prop),
      Adequate Causes deg Pos ∧ Original Causes true ∧ deg true false = 0 ∧
        0 < deg false false :=
  ⟨fun x y => x = true ∧ y = false, fun x p => if p then 1 else if x then 0 else 1,
    fun p => p = true,
    fun x y p _ hp => by subst hp; simp,
    fun y e => by cases y <;> simp_all, rfl, by decide⟩

/-- The principle is needed. If intelligence may arise in the effect without being
in the cause (emergence), the original being need not be intelligent. -/
theorem intelligent_origin_needs_adequacy :
    ∃ (deg : Bool → Unit → Nat) (Causes : Bool → Bool → Prop),
      Original Causes true ∧ deg true () = 0 ∧ 0 < deg false () :=
  ⟨fun x _ => if x then 0 else 1, fun x y => x = true ∧ y = false,
    fun y e => by cases y <;> simp_all, rfl, by decide⟩

/-! ### Composition adds nothing

"If infinite compositions or divisions be made eternally, the things will still be
but eternally the same." A composite is a list of parts; a property of
composites is inherited if whenever the composite has it, some part has it. -/

section Composition
variable {β : Type}

def Inherited (Q : List β → Prop) : Prop := ∀ c, Q c → ∃ x ∈ c, Q [x]

/-- With composition adding nothing, an intelligent composite has an intelligent
part. So a world built from unintelligent parts has no intelligence. -/
theorem no_intelligence_from_parts (Q : List β → Prop) (i : Inherited Q)
    {c : List β} (h : Q c) (none : ∀ x ∈ c, ¬ Q [x]) : False :=
  let ⟨x, hx, q⟩ := i c h
  none x hx q

/-- Structural properties are not inherited: a composite is a pair though neither
part is. Clarke's "composition adds nothing" is true of the qualities of the parts
and false of properties of the arrangement, such as number. Whether intelligence
is more like "pair" (Hobbes, as Clarke reports him: a name for certain figures and
motions) or more like figure is the premise on which the second argument rests;
Clarke answers that if it were like "pair" the mode and not the substance would
think, which he takes to be absurd. -/
theorem structural_property_not_inherited :
    ∃ Q : List Bool → Prop, Q [true, false] ∧ ¬ Inherited Q :=
  ⟨fun c => 2 ≤ c.length, by decide,
    fun i => by
      obtain ⟨x, hx, q⟩ := i [true, false] (by decide)
      simp at q⟩

end Composition

end Clarke
