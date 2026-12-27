import Aquinas.Basic

/-! # Regress per se and per accidens; the arguments of the *Contra Gentiles* I.13

Latin: *Summa theologiae* I q.46 a.2 ad 7: "in causis efficientibus impossibile est
procedere in infinitum per se ... Sed per accidens in infinitum procedere in causis
agentibus non reputatur impossibile." (corpusthomisticum.org, read.)
*Summa contra Gentiles* I.13 (Latin and English in one page, isidore.co, read in
full): three reasons that movers do not go back without end: that infinitely many
bodies would be moved in a finite time; that without a first no later one moves;
that all would move instrumentally and nothing would be the principal mover. -/

namespace Aquinas

section Instrumental
variable {α : Type} (c : α → α → Prop) (Own : α → Prop) (Act : α → Prop)

/-- "Id quod movet instrumentaliter, non potest movere nisi sit aliquid quod
principaliter moveret": what acts either has its own power or has a mover that acts. -/
def ActsOnlyByOwnOrMover : Prop := ∀ x, Act x → Own x ∨ ∃ y, c y x ∧ Act y

/-- An endless series of purely instrumental movers, all acting at once, breaks no
rule just stated. The third reason of I.13 needs more than that. -/
theorem instrumental_regress_needs_source :
    ∃ (c : Nat → Nat → Prop) (Own Act : Nat → Prop),
      ActsOnlyByOwnOrMover c Own Act ∧ (∀ n, c (n + 1) n) ∧ (∀ n, ¬ Own n) ∧ Act 0 :=
  ⟨fun y x => y = x + 1, fun _ => False, fun _ => True,
    fun n _ => Or.inr ⟨n + 1, rfl, trivial⟩, fun _ => rfl, fun _ h => h, trivial⟩

/-- What acts has its action from a member of its series that has its own power:
itself, or one that moves it at some remove. -/
def ActionHasSource : Prop := ∀ x, Act x → Own x ∨ ∃ y, Own y ∧ Relation.TransGen c y x

/-- With that premise, a series in which none has its own power cannot act. -/
theorem no_principal_no_action (n : ∀ x, ¬ Own x) (s : ActionHasSource c Own Act) (x : α)
    (a : Act x) : False :=
  (s x a).elim (n x) (fun ⟨y, h, _⟩ => n y h)

end Instrumental

section Bodies
/-- The first reason of I.13: the movers are bodies, each moved while it moves, so
all are moved at once; being in contact they make one body, infinite in size, moved
in finite time. -/
def half : Nat → Rat
  | 0 => 1
  | n + 1 => half n / 2

def total : Nat → Rat
  | 0 => 0
  | n + 1 => total n + half n

theorem half_pos (n : Nat) : 0 < half n := by
  induction n with
  | zero => simp [half]; grind
  | succ n ih => simp only [half]; grind

theorem total_eq (N : Nat) : total N = 2 - 2 * half N := by
  induction N with
  | zero => simp [total, half]; grind
  | succ n ih => simp only [total, half]; grind

/-- Infinitely many bodies, each of positive size, in contact, with a finite total:
the first reason takes "infinitely many bodies" for "an infinite body", which is
true if their sizes do not shrink and false if they do. -/
theorem infinitely_many_bodies_finite_body_needs_least_size :
    (∀ n, 0 < half n) ∧ ∀ N, total N < 2 :=
  ⟨half_pos, fun N => by have := total_eq N; have := half_pos N; grind⟩

/-- With a least size (here whole units) the total passes every bound. -/
theorem least_size_infinite (size : Nat → Nat) (least : ∀ n, 1 ≤ size n) (B : Nat) :
    ∃ N, B < (List.range N).foldl (fun s n => s + size n) 0 := by
  have key : ∀ N, N ≤ (List.range N).foldl (fun s n => s + size n) 0 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have := least n
      omega
  exact ⟨B + 1, by have := key (B + 1); omega⟩

end Bodies

section PerAccidens
/-- The sense in which an endless regress of generators is allowed (ad 7): each man
is begotten by an earlier man, each generating as a man and not as the son of
another, so no one's act waits on anyone else's now. Times are integers, endless
into the past, and between any past day and today only finitely many days lie
(ad 6: "transitus semper intelligitur a termino in terminum"). -/
theorem endless_past_each_step_finite :
    ∀ d : Int, d ≤ 0 → ∃ n : Nat, d + n = 0 := by
  intro d h
  exact ⟨(-d).toNat, by omega⟩

theorem no_first_day : ∀ d : Int, ∃ e : Int, e < d := fun d => ⟨d - 1, by omega⟩

/-- The generation of each by the one before depends on the earlier act having
happened and on nothing at the same time: one rank, no simultaneous ordering. -/
theorem per_accidens_regress_not_excluded :
    ∃ (begets : Int → Int → Prop), (∀ d, begets (d - 1) d) ∧ ∀ d e, begets d e → d < e :=
  ⟨fun d e => d + 1 = e, fun d => by omega, fun d e h => by omega⟩

end PerAccidens

end Aquinas
