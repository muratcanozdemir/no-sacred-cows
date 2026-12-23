/-
  Three senses of "reason", and how far the argument concerning induction reaches.

  Read: Millican, PhD (1996), §6.1-6.3 (the puzzle of Hume's attitude to
  induction; the three senses; the T117n footnote and T225 as the demarcation;
  against the reading of Beauchamp, Mappes and Rosenberg). Beauchamp and
  Rosenberg (1981), Baier (1991), Broughton (1983), Arnold (1983) are cited at
  second hand through Millican.
-/
namespace Hume.Re

/-! ### The four candidate sources of a rational ground for extrapolation

Millican (§6.3) lists the four sources Hume examines: intuition, demonstration,
the senses, and probability. A *reading* says which of them the argument
removes. -/

inductive Source | intuition | demonstration | senses | probability
  deriving DecidableEq

/-- What is left as a rational ground for the step from observed to unobserved
once some sources are removed. -/
def left (removed : List Source) : List Source :=
  [Source.intuition, .demonstration, .senses, .probability].filter (· ∉ removed)

/-- The anti-rationalist reading (Beauchamp, Mappes, Rosenberg): the argument
removes only the a priori sources. -/
def aPriori : List Source := [.intuition, .demonstration]

/-- Millican's reading: it removes all four. -/
def allFour : List Source := [.intuition, .demonstration, .senses, .probability]

/-- On the anti-rationalist reading, probable perception, Locke's own ground,
is left standing, so the conclusion is only fallibilism. -/
theorem fallibilism_only : Source.probability ∈ left aPriori := by decide

/-- On Millican's reading nothing is left: "no reason whatever". -/
theorem nothing_left : left allFour = [] := by decide

/-! ### Three senses of reason and the demarcation of the imagination

Operations of the mind: demonstrative reasoning, probable reasoning from the
universal principles (custom), and the changeable ones (caprice, credulity,
the doctrine of sympathies). -/

inductive Op | intuitive | demonstrative | probable | caprice
  deriving DecidableEq

/-- The rigorous sense of "reason", used in the argument. -/
def rigorous : Op → Prop | .demonstrative => True | .intuitive => True | _ => False
/-- The neutral sense: every operation that reasons, however weakly. -/
def neutral : Op → Prop | .caprice => False | _ => True
/-- The restricted imagination of T117n: the operations "opposed to reason", that is
excluding demonstrative and probable reasoning. -/
def imagination : Op → Prop | .caprice => True | _ => False

/-- The footnote read to the letter (Garrett): imagination is everything except
demonstrative and probable reasoning. -/
def literalImagination : Op → Prop
  | .demonstrative => False | .probable => False | _ => True

/-- Read to the letter, the footnote puts intuition, "the supposedly rock-solid
basis of demonstration", on the side of "whimsies and prejudices". Millican's
objection, and the reason he reads the line as drawn by respectability (T225,
T267), not by whether an operation is inferential. -/
theorem literal_footnote_classes_intuition_with_whimsy :
    literalImagination .intuitive ∧ literalImagination .caprice := by
  simp [literalImagination]

/-- The two readings of "imagination" differ at intuition and nowhere else. -/
theorem readings_differ_only_at_intuition :
    ∀ o, literalImagination o ↔ (imagination o ∨ o = .intuitive) := by
  intro o; cases o <;> simp [literalImagination, imagination]

/-- The sense in which Hume holds probable reasoning reasonable: the footnote
(T117n) gives imagination without the reasonings, so probable reasoning lands on
the understanding's side. -/
theorem probable_is_reason_in_the_footnote_sense :
    ¬ imagination .probable ∧ ¬ rigorous .probable ∧ neutral .probable := by
  simp [imagination, rigorous, neutral]

/-- Why the rigorous sense is not the footnote sense: the two come apart exactly at
probable reasoning. -/
theorem senses_differ_at_probable : rigorous .probable ≠ neutral .probable := by
  simp [rigorous, neutral]

/-- T225: a theory is subverted when a principle it rests on conflicts with the
output of a universal principle. A conflict is a claim and its denial. -/
structure Theory where
  claims : Nat → Bool        -- what it asserts of each matter, true or false
  universal : Nat → Bool     -- what custom asserts of the same matters

def Subverted (t : Theory) : Prop := ∃ n, t.claims n ≠ t.universal n

/-- Rigorous reason cannot condemn a theory that never meets custom: if it agrees
with the universal principle everywhere it is untouched. Hume's demarcation
works only through conflict. -/
theorem agreement_is_not_subverted (t : Theory) (h : ∀ n, t.claims n = t.universal n) :
    ¬ Subverted t := fun ⟨n, hn⟩ => hn (h n)

/-- The sympathies theory against custom about falling bodies (matter 0): a
theory with content that does conflict, so the principle behind it is subverted
by a "due contrast and opposition". -/
def sympathies : Theory := ⟨fun _ => true, fun n => n != 0⟩

theorem sympathies_subverted : Subverted sympathies := ⟨0, by decide⟩

/-- But the criterion has no purchase on the principle that custom itself rests
on: a theory identical to custom is never subverted, however groundless. The
norm is consistency with an unfounded belief, as Millican says. -/
def custom : Theory := ⟨fun n => n != 0, fun n => n != 0⟩

theorem custom_not_subverted : ¬ Subverted custom :=
  agreement_is_not_subverted custom (fun _ => rfl)

/-! ### Foundation and cause (Millican 2012, §3.4 and §4)

Reason is the cognitive faculty. An inductive inference is an operation of reason
that is driven by a sub-process which is not cognitive: custom. The difference
between a cognitive *foundation* and a mere *cause* is what lets Hume call
induction both an operation of reason and "not determined by reason". -/

/-- A process is built from steps. A step is cognitive (perception, intuition,
demonstration) or not (custom, association). -/
inductive Proc where
  | step (cognitive : Bool)
  | on (cognitive : Bool) (below : Proc)

/-- Cognitive all the way down: Locke's picture, with the probable connexion
perceived. -/
def Proc.allCognitive : Proc → Bool
  | .step c => c
  | .on c p => c && p.allCognitive

/-- Whether the process is itself a cognitive operation, looking at the top only. -/
def Proc.cognitiveTop : Proc → Bool
  | .step c => c
  | .on c _ => c

/-- Locke: a perceived probable connexion, which is cognitive throughout. -/
def locke : Proc := .on true (.step true)

/-- Hume: a conscious inference that rests on custom, which is not cognitive. -/
def hume : Proc := .on true (.step false)

theorem locke_founded : locke.allCognitive = true := by decide

/-- Induction on Hume's account is an operation of reason, yet not founded on
reason all the way down. -/
theorem induction_is_reason_but_not_founded :
    hume.cognitiveTop = true ∧ hume.allCognitive = false := by decide

/-- The regress premise: whatever is an operation of reason must be cognitive all
the way down. With it, Hume's account makes induction no operation of reason at
all. That is the rationalism-or-scepticism fork that Millican says Hume avoids. -/
def AllTheWayDown (p : Proc) : Prop := p.cognitiveTop = true → p.allCognitive = true

instance (p : Proc) : Decidable (AllTheWayDown p) := by unfold AllTheWayDown; infer_instance

theorem regress_premise_condemns_humean_induction : ¬ AllTheWayDown hume := by decide

theorem regress_premise_holds_of_locke : AllTheWayDown locke := by decide

/-! ### Founding is not causing (Millican 2009, §7.1-7.2)

If "founded on" is one transitive relation, and being founded on the imagination
excludes being founded on reason, then a belief reached by induction is founded on
custom, hence on the imagination, hence not on reason. Hume then cannot treat
induction as reasoning. The Abstract and Enquiry avoid this by letting custom
*cause* inference (19 passages) and never *found* it. -/

/-- Nodes: a belief, the inductive inference it comes from, and custom. -/
inductive Node | bel | inf | cus
  deriving DecidableEq

open Node

/-- Edges of a single relation, read "x is founded on y". -/
def OneRel : Node → Node → Bool
  | bel, inf => true
  | inf, cus => true     -- the Treatise: custom as a foundation
  | _, _ => false

/-- Founding as the transitive closure over three nodes. -/
def FoundedOn (r : Node → Node → Bool) (x y : Node) : Bool :=
  r x y || (r x bel && r bel y) || (r x inf && r inf y) || (r x cus && r cus y)

theorem belief_founded_on_custom_via_one_relation : FoundedOn OneRel bel cus = true := by
  decide

/-- Exclusivity: what is founded on custom is not founded on reason. So the belief,
which is founded on the inference, is also founded on custom and thereby excluded
from reason. -/
def Excluded (r : Node → Node → Bool) (x : Node) : Bool := FoundedOn r x cus

theorem one_relation_excludes_induced_belief : Excluded OneRel bel = true := by decide

/-- The Enquiry: custom is a cause only. The founding relation has no edge into
custom, so the belief is founded on the inference and on nothing non-cognitive. -/
def FoundingOnly : Node → Node → Bool
  | bel, inf => true
  | _, _ => false

theorem founding_alone_does_not_reach_custom : Excluded FoundingOnly bel = false := by
  decide

end Hume.Re
