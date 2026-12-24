/-! Necessity of baptism, infants, and the timing of baptism.

Trent baptism V: baptism is "not necessary unto salvation" is anathema. Dositheus,
decree 16: "baptism is necessary even for infants"; Augsburg IX: "children are to be
baptized", and the Anabaptists are condemned for saying children "are saved without
Baptism". Westminster XXVIII.5: salvation is not "so inseparably annexed" to baptism.
Tertullian, *On Baptism* 18 (Thelwall's translation, ANF vol. 3): delay is preferable,
"principally ... in the case of little children". -/

namespace Baptism.Faith

variable {P : Type}

/-- Dositheus 16, Trent V: nobody is saved who is not baptized (baptism "of the highest
necessity"). -/
def Necessary (saved baptized : P → Prop) : Prop := ∀ x, saved x → baptized x

/-- Dositheus 16 and Augsburg IX: infants are saved when they are saved by baptism, so a
saved infant is a baptized one. A direct consequence of `Necessary`. -/
theorem saved_infant_baptized (saved baptized infant : P → Prop) (h : Necessary saved baptized)
    (x : P) (hi : infant x) (hs : saved x) : baptized x ∧ infant x := ⟨h x hs, hi⟩

/-- An unbaptized infant who dies is not saved, given `Necessary`. -/
theorem unbaptized_not_saved (saved baptized : P → Prop) (h : Necessary saved baptized)
    (x : P) (hn : ¬ baptized x) : ¬ saved x := fun hs => hn (h x hs)

/-- Westminster XXVIII.5 refuses `Necessary`: some unbaptized person is saved, and nothing
else needs to change. The model has one person, unbaptized and saved. -/
theorem reformed_denies_necessity :
    ∃ (saved baptized : Unit → Prop), ¬ Necessary saved baptized :=
  ⟨fun _ => True, fun _ => False, fun h => h () trivial⟩

/-! ### Tertullian's delay -/

/-- A life has an accumulated number of sins at each time, which does not decrease. -/
def Mono (s : Nat → Nat) : Prop := ∀ a b, a ≤ b → s a ≤ s b

/-- Tertullian, 18, with Trent XI: baptism forgives the sins done before it and is not
repeated. The unforgiven residue at death time `d`, for baptism at time `t ≤ d`, is the sins
done in between. -/
def residue (s : Nat → Nat) (t d : Nat) : Nat := s d - s t

/-- The later the baptism, the smaller the residue, so long as it is before death. -/
theorem later_baptism_smaller_residue (s : Nat → Nat) (hs : Mono s) {t t' d : Nat}
    (h : t ≤ t') (_hd : t' ≤ d) : residue s t' d ≤ residue s t d := by
  unfold residue
  have := hs t t' h
  omega

/-- Baptism at the last moment (t = d) leaves nothing unforgiven. -/
theorem last_moment_clean (s : Nat → Nat) (d : Nat) : residue s d d = 0 := by
  unfold residue; omega

/-- What is lost if baptism is at time `t` and death at `d`: the residue if baptized in time,
and a fixed loss `L` if death comes first. `L` is what `Necessary` makes of dying
unbaptized; without it, `L` is only the unforgiven sins `s d`. -/
def cost (s : Nat → Nat) (L t d : Nat) : Nat := if t ≤ d then residue s t d else L

/-- If death comes after the baptism, the later baptism is never worse than baptism at 0. -/
theorem delay_not_worse_if_alive (s : Nat → Nat) (hs : Mono s) (L t d : Nat) (h : t ≤ d) :
    cost s L t d ≤ cost s L 0 d := by
  have h0 : 0 ≤ d := Nat.zero_le d
  simp only [cost, h, h0, ite_true]
  exact later_baptism_smaller_residue s hs (Nat.zero_le t) h

/-- If death comes before the delayed baptism and the loss `L` exceeds the sins accumulated,
baptism at 0 is strictly better. With `Necessary`, `L` is eternal loss and exceeds any `s d`. -/
theorem delay_loses_if_death_first (s : Nat → Nat) (L t d : Nat) (h : d < t)
    (hL : s d - s 0 < L) : cost s L 0 d < cost s L t d := by
  have h0 : 0 ≤ d := Nat.zero_le d
  have h1 : ¬ t ≤ d := by omega
  simp only [cost, h0, h1, ite_true, if_false]
  exact hL

/-- Tertullian's advice and Trent's rule on necessity are compatible only if death time is
known: delaying to `t` is not worse in any world where death is at or after `t`, and worse
in every world where it is before, if the loss is large. -/
theorem delay_depends_on_death_time (s : Nat → Nat) (hs : Mono s) (L t : Nat)
    (hL : ∀ d, s d - s 0 < L) :
    (∀ d, t ≤ d → cost s L t d ≤ cost s L 0 d) ∧
    (∀ d, d < t → cost s L 0 d < cost s L t d) :=
  ⟨fun d h => delay_not_worse_if_alive s hs L t d h,
   fun d h => delay_loses_if_death_first s L t d h (hL d)⟩

end Baptism.Faith
