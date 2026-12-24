/-! Who is elected, and why: Westminster III.2–7, Dort I.6–7 and 15, Formula of Concord XI,
Dositheus 3, Trent 6 canon 17.

Dositheus 3: God "would have all men to be saved" but "foreknew the one would make a right use of
their free-will, and the other a wrong, He predestinated the one, or condemned the other".
Westminster III.2, 5: God "hath [not] decreed anything because he foresaw it as future", chose
"without any foresight of faith, or good works". Dort I.6: that "some receive from God the gift of
faith within time, and that others do not, stems from his eternal decree". Formula of Concord,
Epitome XI.3–9: foreknowledge "is not the cause of evil", election is "a cause of their
salvation", and Christ "is in earnest" that all should come to Him. -/

namespace Predestination.Election

/-! ### The four sentences about God's will -/

/-- A frame for the question whether God's will to save all is effective. -/
structure Frame where
  Person : Type
  /-- God wills, in the sense the text intends, that this person be saved. -/
  wills : Person → Prop
  saved : Person → Prop

/-- Dositheus 3, Formula of Concord XI.9, 1 Timothy 2:4: God wills every person's salvation. -/
def WillsAll (F : Frame) : Prop := ∀ x, F.wills x

/-- Aquinas I q.19 a.8: "the divine will is perfectly efficacious": what God wills, comes
about; Westminster III.1. -/
def Efficacious (F : Frame) : Prop := ∀ x, F.wills x → F.saved x

/-- Westminster III.7, Formula of Concord XI.11 ("many are called and few chosen"), Dositheus 3
(some are "consigned to eternal condemnation"): some are not saved. -/
def SomeLost (F : Frame) : Prop := ∃ x, ¬ F.saved x

/-- The three cannot hold together, with `wills` the same sense in all. -/
theorem triad_inconsistent (F : Frame) (h1 : WillsAll F) (h2 : Efficacious F) (h3 : SomeLost F) :
    False := by
  obtain ⟨x, hx⟩ := h3
  exact hx (h2 x (h1 x))

/-- Westminster III.6–7, Dort I.6, 15: the will that comes about is a will to save the elect
only; the will in 1 Timothy 2:4 is a will of another kind (revealed, of precept). Both
`Efficacious` and `SomeLost` hold, `WillsAll` fails of the efficacious will. -/
theorem exit_will_of_decree_only : ∃ F : Frame, Efficacious F ∧ SomeLost F ∧ ¬ WillsAll F :=
  ⟨⟨Bool, fun x => x = true, fun x => x = true⟩, fun _ h => h, ⟨false, fun h => absurd h (by decide)⟩,
    fun h => absurd (h false) (by decide)⟩

/-- Dositheus 3: God wills all, and what He wills depends on the creature's right use of free
will: `Efficacious` does not hold of the will to save simply. -/
theorem exit_will_conditional : ∃ F : Frame, WillsAll F ∧ SomeLost F ∧ ¬ Efficacious F :=
  ⟨⟨Bool, fun _ => True, fun x => x = true⟩, fun _ => trivial, ⟨false, fun h => absurd h (by decide)⟩,
    fun h => absurd (h false trivial) (by decide)⟩

/-- Everyone saved: the only other exit. No document read takes it; Formula XI.11 and the
others deny `¬ SomeLost`. -/
theorem exit_all_saved : ∃ F : Frame, WillsAll F ∧ Efficacious F ∧ ¬ SomeLost F :=
  ⟨⟨Unit, fun _ => True, fun _ => True⟩, fun _ => trivial, fun _ _ => trivial,
    fun ⟨_, h⟩ => h trivial⟩

/-! ### Election because of faith, or faith because of election -/

/-- An explanatory order on facts about a person, as in "chosen because of", "has faith
because of". -/
structure Order where
  Fact : Type
  because : Fact → Fact → Prop

/-- Explanation does not run both ways between two facts. -/
def Asymmetric (O : Order) : Prop := ∀ a b, O.because a b → ¬ O.because b a

/-- Dositheus 3 and Westminster III.5 about one person: election is because of the foreseen
faith, or it is not. -/
def ElectionBecauseOfFaith (O : Order) (elect faith : O.Fact) : Prop := O.because faith elect

/-- Dort I.6, 7 and Westminster III.6: faith is given because of the election. -/
def FaithBecauseOfElection (O : Order) (elect faith : O.Fact) : Prop := O.because elect faith

/-- Dositheus's order and Dort's cannot both hold of the same two facts if explanation is
asymmetric. A named premise: that the foreseen faith in Dositheus and the faith given in Dort
are the same fact (Dositheus has it come with prevenient grace to all; Dort has it come with
election alone). -/
theorem election_order_needs_different_faith (O : Order) (hA : Asymmetric O)
    (elect faith : O.Fact) :
    ¬ (ElectionBecauseOfFaith O elect faith ∧ FaithBecauseOfElection O elect faith) :=
  fun ⟨h1, h2⟩ => hA _ _ h1 h2

/-- Unconditional election with faith given: `FaithBecauseOfElection` holds and its converse
does not; a model. -/
theorem unconditional_order_consistent :
    ∃ (O : Order) (e f : O.Fact), Asymmetric O ∧ FaithBecauseOfElection O e f ∧
      ¬ ElectionBecauseOfFaith O e f := by
  refine ⟨⟨Bool, fun a b => a = true ∧ b = false⟩, true, false, ?_, ⟨rfl, rfl⟩, ?_⟩
  · intro a b ⟨ha, hb⟩ ⟨hb', ha'⟩; rw [ha] at ha'; exact absurd ha' (by decide)
  · intro ⟨h, _⟩; exact absurd h (by decide)

/-- Conditional election: the converse model. -/
theorem conditional_order_consistent :
    ∃ (O : Order) (e f : O.Fact), Asymmetric O ∧ ElectionBecauseOfFaith O e f ∧
      ¬ FaithBecauseOfElection O e f := by
  refine ⟨⟨Bool, fun a b => a = false ∧ b = true⟩, true, false, ?_, ⟨rfl, rfl⟩, ?_⟩
  · intro a b ⟨ha, hb⟩ ⟨hb', ha'⟩; rw [ha] at ha'; exact absurd ha' (by decide)
  · intro ⟨h, _⟩; exact absurd h (by decide)

end Predestination.Election
