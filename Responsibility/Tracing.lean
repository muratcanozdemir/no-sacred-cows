/-! Two arguments that nobody, or hardly anybody, is to blame have one shape.
Blame for an act is sent back to an earlier one, unless the act is of a kind
where blame can start; and there is a first act. So blame starts, and where
nothing is of that kind, there is none.

The ignorance argument is Zimmerman’s and Rosen’s, as the *Stanford
Encyclopedia* reports it; the other is G. Strawson’s (1994). -/

namespace Responsibility.Tracing

variable {Act : Type}

/-- Blame for `a` is traced back, step by step, to `o`. -/
inductive Traces (earlier : Act → Act → Prop) (blame : Act → Prop) : Act → Act → Prop
  | here (a) : Traces earlier blame a a
  | back {a b o} : earlier b a → blame b → Traces earlier blame b o → Traces earlier blame a o

/-- Blame for an act that cannot start it comes from an earlier blameworthy act. -/
def SentBack (earlier : Act → Act → Prop) (blame starts : Act → Prop) : Prop :=
  ∀ a, blame a → starts a ∨ ∃ b, earlier b a ∧ blame b

theorem origin {earlier : Act → Act → Prop} {blame starts : Act → Prop}
    (first : WellFounded earlier) (h : SentBack earlier blame starts) (a : Act) :
    blame a → ∃ o, Traces earlier blame a o ∧ blame o ∧ starts o := by
  induction a using first.induction with
  | h a ih =>
    intro ha
    rcases h a ha with hs | ⟨b, hb, hbl⟩
    · exact ⟨a, .here a, ha, hs⟩
    · obtain ⟨o, ht, ho, hs⟩ := ih b hb hbl
      exact ⟨o, .back hb hbl ht, ho, hs⟩

/-- **The ignorance argument.** If blame for an act done without seeing that it
is wrong comes from an earlier blameworthy act, then every blameworthy act goes
back to one done knowing it to be wrong. -/
theorem all_blame_is_from_knowing_wrong {earlier : Act → Act → Prop}
    {blame knowingWrong : Act → Prop} (first : WellFounded earlier)
    (h : SentBack earlier blame knowingWrong) {a} (ha : blame a) :
    ∃ o, Traces earlier blame a o ∧ blame o ∧ knowingWrong o :=
  origin first h a ha

/-- **The basic argument.** If being to blame for an act always needs being to
blame for something earlier, which made one as one is, nobody is to blame. -/
theorem nobody {earlier : Act → Act → Prop} {blame : Act → Prop} (first : WellFounded earlier)
    (h : ∀ a, blame a → ∃ b, earlier b a ∧ blame b) (a : Act) : ¬ blame a := fun ha => by
  obtain ⟨_, _, _, hs⟩ := origin (starts := fun _ => False) first (fun x hx => .inr (h x hx)) a ha
  exact hs

/-- A first act is needed: with an unending past, each blameworthy act can trace
to an earlier one for ever. -/
theorem needs_a_first_act : ∃ (earlier : Int → Int → Prop) (blame : Int → Prop),
    (∀ a, blame a → ∃ b, earlier b a ∧ blame b) ∧ blame 0 :=
  ⟨fun b a => b = a - 1, fun _ => True, fun a _ => ⟨a - 1, rfl, trivial⟩, trivial⟩

/-- And dropping the sending back of blame for even one kind of act is enough
for someone to be to blame. -/
theorem one_start_is_enough : ∃ (earlier : Bool → Bool → Prop) (blame starts : Bool → Prop),
    WellFounded earlier ∧ SentBack earlier blame starts ∧ blame true := by
  refine ⟨fun _ _ => False, (· = true), (· = true), ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩,
    fun a ha => .inl ha, rfl⟩

end Responsibility.Tracing
