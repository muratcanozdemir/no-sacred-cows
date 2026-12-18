/-! P29, P33: could things have been otherwise? -/

namespace Spinoza

structure Frame where
  World : Type
  Nature : Type
  Mode : Type
  /-- God's nature as it is in a given possible world. -/
  nature : World → Nature
  existsIn : World → Mode → Prop

variable (F : Frame)

/-- P11, P20: God's nature could not have been different. -/
def NatureNecessary : Prop := ∀ w v, F.nature w = F.nature v

/-- P16: the nature settles which modes exist. -/
def NatureDetermines : Prop :=
  ∀ w v, F.nature w = F.nature v → ∀ m, F.existsIn w m ↔ F.existsIn v m

/-- P29, P33: every world has the same modes. -/
def Necessitarian : Prop := ∀ w v m, F.existsIn w m ↔ F.existsIn v m

variable {F : Frame}

theorem p33 (n : NatureNecessary F) (d : NatureDetermines F) : Necessitarian F :=
  fun w v m => d w v (n w v) m

/-- Once the nature is necessary, P16 in this form is P33 itself. -/
theorem determines_iff_necessitarian (n : NatureNecessary F) :
    NatureDetermines F ↔ Necessitarian F :=
  ⟨p33 n, fun h w v _ m => h w v m⟩

/-! P28 at every world does not help: the whole series may be there or not.
World `true` has finite modes 0, 1, 2, …; world `false` has none. -/

def series : Frame where
  World := Bool
  Nature := Unit
  Mode := Nat
  nature := fun _ => ()
  existsIn := fun w _ => w = true

theorem series_natureNecessary : NatureNecessary series := fun _ _ => rfl

/-- In each world, every existing finite mode has its cause existing too. -/
theorem series_p28 (w : series.World) (n : Nat) (h : series.existsIn w n) :
    series.existsIn w (show Nat from n + 1) := h

theorem series_contingent : ¬ Necessitarian series :=
  fun h => Bool.noConfusion ((h true false (0 : Nat)).mp rfl)

end Spinoza
