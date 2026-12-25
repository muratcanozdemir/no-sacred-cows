import Hume.Basic

/-! Section X: miracles.

Probabilities are counted out of a whole number of cases, so that the arithmetic
is exact. -/

namespace Hume.H10

/-- §10 ¶86. "A weaker evidence can never destroy a stronger." True of one item
against one: the difference keeps the stronger side. -/
theorem a1 (strong weak : Nat) (h : weak < strong) : 0 < strong - weak := by omega

/-- Several weaker items can outweigh it, if they add. -/
theorem a1_needs_no_adding : ∃ strong weak₁ weak₂ : Nat,
    weak₁ < strong ∧ weak₂ < strong ∧ strong < weak₁ + weak₂ :=
  ⟨3, 2, 2, by decide, by decide, by decide⟩

/-- What is left when the smaller number is deducted from the greater. -/
def remainder (a b : Nat) : Nat := a - b

/-- `a` to `b` is a greater proportion than `c` to `d`, for positive `b` and `d`. -/
def Outweighs (a b c d : Nat) : Prop := c * b < a * d

/-- §10 ¶87. "Deduct the smaller number from the greater, in order to know the
exact force." 100 against 50 and 51 against 1 leave the same remainder, but one
is two to one and the other fifty-one to one. -/
theorem a2_refutes_subtraction :
    remainder 100 50 = remainder 51 1 ∧ Outweighs 51 1 100 50 := by
  unfold remainder Outweighs; decide

/-- §10 ¶88. If testimony has no authority but what observation gives it, then
with nothing observed about witnesses it has none. -/
theorem a3 (checked credit : Nat) (only : credit ≤ checked) (none : checked = 0) : credit = 0 := by
  omega

/-- A witness trusted before any check has credit with nothing observed. -/
theorem a3_needs_reduction : ∃ byDefault checked credit : Nat,
    credit = byDefault + checked ∧ checked = 0 ∧ 0 < credit :=
  ⟨1, 0, 1, rfl, rfl, Nat.one_pos⟩

/-- §10 ¶90. "A uniform experience against every miraculous event": uniform only
if the reports in dispute are left out of it. -/
theorem a4 (experience : List Bool) (disputed : Bool) (h : disputed = true)
    (counted : disputed ∈ experience) : ¬ ∀ e ∈ experience, e = false :=
  fun uniform => by simp [uniform disputed counted] at h

/-- Leave the report out and the experience is uniform; count it and it is not. -/
theorem a4_needs_exclusion : ∃ experience : List Bool,
    (∀ e ∈ experience.erase true, e = false) ∧ ¬ ∀ e ∈ experience, e = false :=
  ⟨[false, true], by decide, by decide⟩

/-! #### §10 ¶91: the maxim -/

/-- Earman's reading. Of `t` cases where the miracle is reported, it happened in
`m`. "Falsehood more miraculous than the fact" then says only that the report is
more often true than not. -/
theorem a5_token (m t : Nat) (h : m ≤ t) : t - m < m ↔ t < 2 * m := by omega

/-- Millican's reading. The event occurs `m` times in `d`; this kind of witness
is wrong `f` times in `d`, whatever happened. Then a report is more often true
than false exactly when the witness errs less often than the event occurs. -/
theorem a5_type (d m f : Nat) (hm : m ≤ d) (hf : f ≤ d) :
    (d - m) * f < m * (d - f) ↔ f < m := by
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm m f]
  have h₁ : f * m ≤ d * f := Nat.mul_comm f m ▸ Nat.mul_le_mul hm (Nat.le_refl f)
  have h₂ : f * m ≤ m * d := Nat.mul_comm f m ▸ Nat.mul_le_mul (Nat.le_refl m) hf
  have h₃ : d * f < m * d ↔ f < m := by
    rw [Nat.mul_comm m d]
    exact ⟨fun h => Nat.lt_of_mul_lt_mul_left h,
      fun h => Nat.mul_lt_mul_of_pos_left h (by omega)⟩
  omega

/-- A lottery of 1000 numbers, drawn 10000 times, each ten times. The paper is
wrong one time in ten: more often than 79 comes up. When it is wrong it names
some other number at random. -/
theorem a5_refutes_maxim :
    let draws := 10000
    let draws79 := 10
    let true79 := 9
    let wrong := (draws - draws79) / 10
    let false79 := wrong / 999
    draws79 * 10 < draws ∧ false79 < true79 ∧ false79 = 1 := by decide

/-- The maxim is still enough. Let the witness err `f` times in `d`, and let `q`
of the `d` cases without the event yield this very false report, which is no more
often than the witness errs. If errors are rarer than the event, the report is
more likely true than false, however the errors are spread. So the maxim is never
too lenient. Its "not till then" is what fails. -/
theorem a5_sufficient (d m f q : Nat) (hm : m ≤ d) (hf : f ≤ d) (one : q ≤ f) (maxim : f < m) :
    (d - m) * q < m * (d - f) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ one) ((a5_type d m f hm hf).2 maxim)

/-- Millican's revised maxim. The event occurs `m` times in `d` and is reported
in `s` of each `d` of those; it fails to occur and is reported all the same in `q`
of each `d`. A credible report needs `q < m`, provided the event is no likelier
than its going unreported when it happens. -/
theorem a5_revised (d m s q : Nat) (rare : s ≤ d - m) (credible : (d - m) * q < m * s) :
    q < m := by
  have h : (d - m) * q < (d - m) * m :=
    Nat.lt_of_lt_of_le credible (Nat.mul_comm m (d - m) ▸ Nat.mul_le_mul_left m rare)
  exact Nat.lt_of_mul_lt_mul_left h

/-- Without the proviso: an event that happens nine times in ten can be credibly
reported by a witness who reports it falsely as often. -/
theorem a5_revised_needs_rarity : ∃ d m s q : Nat,
    m ≤ d ∧ s ≤ d ∧ q ≤ d ∧ (d - m) * q < m * s ∧ ¬ q < m :=
  ⟨10, 9, 10, 9, by decide, by decide, by decide, by decide, by decide⟩

/-- §10 ¶92-97. No testimony so far has been good enough: that does not settle
what comes next. -/
theorem a6 (n : Nat) : ∃ good : History, (∀ i, i < n → good i = false) ∧ good n = true :=
  extend n (fun _ => false) true

/-- §10 ¶93-94. If wonder and zeal make this kind of report err at least as often
as the event happens, the report is not more likely true than not. -/
theorem a7 (d m f : Nat) (hm : m ≤ d) (hf : f ≤ d) (biased : m ≤ f) :
    ¬ (d - m) * f < m * (d - f) := by
  rw [a5_type d m f hm hf]
  omega

/-- Without that premise: witnesses who err less often than the event occurs. -/
theorem a7_needs_bias : ∃ d m f : Nat, ¬ m ≤ f ∧ (d - m) * f < m * (d - f) :=
  ⟨100, 10, 1, by decide, by decide⟩

/-- §10 ¶95. If each religion's miracle would establish it, and only one religion
can be true, at most one of the miracles happened. -/
theorem a8 {R : Type} (miracle true_ : R → Prop) (establishes : ∀ r, miracle r → true_ r)
    (one : ∀ r s, true_ r → true_ s → r = s) (r s : R) (h : r ≠ s) :
    ¬ (miracle r ∧ miracle s) :=
  fun ⟨mr, ms⟩ => h (one r s (establishes r mr) (establishes s ms))

theorem a8_needs_establishing :
    ∃ (miracle true_ : Bool → Prop), miracle false ∧ miracle true ∧ ¬ true_ false :=
  ⟨fun _ => True, fun r => r = true, trivial, trivial, Bool.false_ne_true⟩

/-- §10 ¶98, "no human testimony can have such force as to prove a miracle".
However long the odds against, independent witnesses each twice as likely to
speak if it happened will pass them. -/
theorem a9_refutes_never (against : Nat) : ∃ witnesses, against < 2 ^ witnesses :=
  ⟨against, Nat.lt_two_pow_self⟩

/-- Witnesses who all repeat one source are worth that source. -/
theorem a9_needs_independence (odds : Nat → Nat) (copies : ∀ n, 0 < n → odds n = 2)
    (against : Nat) (h : 2 ≤ against) : ∀ n, 0 < n → ¬ against < odds n :=
  fun n hn h' => by rw [copies n hn] at h'; omega

/-- Ahmed's point, at its extreme. No witness hears another, yet all may share a
liability that we do not know of. Take `k` equally likely cases. If the event
happened, `n` witnesses all report it in every case. If it did not, they all
report it in the one case where they are all taken in. However many they are,
their agreement favours the event `k` to `1` and no more. -/
def allReport (k n : Nat) (says : Nat → Bool) : Nat :=
  ((List.range k).filter fun c => (List.range n).all fun _ => says c).length

theorem a9_needs_conditional_independence (k n : Nat) (hk : 0 < k) (hn : 0 < n) :
    allReport k n (fun _ => true) = k * allReport k n (fun c => c == 0) := by
  have every : ∀ b : Bool, ((List.range n).all fun _ => b) = b := by
    intro b
    cases b
    · cases n with
      | zero => omega
      | succ m => simp [List.range_succ]
    · simp
  have one : ∀ m, ((List.range (m + 1)).filter fun c => c == 0).length = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [List.range_succ, List.filter_append, List.length_append, ih]; simp
  cases k with
  | zero => omega
  | succ m =>
    have all : ((List.range (m + 1)).filter fun _ => true) = List.range (m + 1) :=
      List.filter_eq_self.2 fun _ _ => rfl
    simp only [allReport, every, one, all, List.length_range, Nat.mul_one]

/-- §10 ¶99. The same witnesses can settle one marvel and not another: eight days
of darkness, with analogies, against a dead queen's return. -/
theorem a10 : ∃ d f darkness return_ : Nat, darkness ≤ d ∧ return_ ≤ d ∧
    (d - darkness) * f < darkness * (d - f) ∧ ¬ (d - return_) * f < return_ * (d - f) :=
  ⟨1000, 10, 20, 1, by decide, by decide, by decide, by decide⟩

end Hume.H10
