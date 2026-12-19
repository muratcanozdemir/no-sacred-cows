/-! §86 to §132: scepticism, time, natural philosophy and motion. -/

namespace Berkeley

/-- §86, §87: where the thing is one thing and the idea another, the same ideas
can go with different things, and the ideas do not say which. -/
theorem gap_allows_doubt :
    ∃ (idea thing : Bool → Bool), idea true = idea false ∧ thing true ≠ thing false :=
  ⟨fun _ => true, id, rfl, by decide⟩

/-- Where the thing is the idea, they do. -/
theorem no_gap_no_doubt {W I : Type} (idea thing : W → I) (same : ∀ w, thing w = idea w)
    (v w : W) (h : idea v = idea w) : thing v = thing w := by rw [same, same, h]

/-- §98: if a spirit's time is nothing but the count of its ideas, there is no
moment of its time without one. -/
theorem soul_always_thinks {I : Type} (ideas : List I) (moment : Fin ideas.length) :
    ∃ i, ideas[moment] = i ∧ i ∈ ideas :=
  ⟨_, rfl, List.getElem_mem _⟩

/-- §101, §102: if everything about a sensible thing is perceived, nothing about
it is hidden. -/
theorem nothing_hidden {Q : Type} (of perceived : Q → Prop) (all : ∀ q, of q → perceived q) :
    ¬ ∃ q, of q ∧ ¬ perceived q :=
  fun ⟨q, h, n⟩ => n (all q h)

/-- §107: whatever has been observed, two rules agree with all of it and part
afterwards. -/
theorem no_demonstration_from_observation (s : Nat → Bool) (seen : Nat) :
    ∃ t : Nat → Bool, (∀ n, n < seen → t n = s n) ∧ t seen ≠ s seen :=
  ⟨fun n => if n < seen then s n else !s n, fun n h => by simp [h], by simp⟩

/-- §112: if motion is change of distance from another body, one body alone
cannot move. -/
theorem one_body_cannot_move {B : Type} (distance : Nat → B → B → Nat)
    (alone : ∀ a b : B, a = b) (self : ∀ t a, distance t a a = 0) (a b : B) (s t : Nat) :
    distance s a b = distance t a b := by rw [alone b a, self, self]

/-- Unless there is motion that is no relation between bodies. -/
theorem lone_motion_needs_no_relation :
    ∃ position : Nat → Unit → Nat, position 0 () ≠ position 1 () :=
  ⟨fun t _ => t, by decide⟩

/-- §113 to §115: two bodies part, and force is on one only, so one only moves. -/
theorem force_picks_the_mover :
    ∃ (changes forced : Bool → Prop), (∀ b, changes b) ∧ (∃ b, changes b ∧ ¬ forced b) ∧
      ∃ b, changes b ∧ forced b :=
  ⟨fun _ => True, (· = true), fun _ => trivial, ⟨false, trivial, by decide⟩,
    ⟨true, trivial, rfl⟩⟩

/-- §114, Newton's bucket: water at rest against the pail, at the start and when
both spin, flat once and hollow once. The surface is not fixed by motion
against the pail, and is by motion against something else. -/
theorem bucket_not_fixed_by_pail :
    ∃ (pail earth hollow : Bool → Bool),
      (¬ ∃ f : Bool → Bool, ∀ s, hollow s = f (pail s)) ∧ ∀ s, hollow s = earth s := by
  refine ⟨fun _ => false, id, id, fun ⟨f, h⟩ => ?_, fun _ => rfl⟩
  exact Bool.noConfusion ((h false).trans (h true).symm)

end Berkeley
