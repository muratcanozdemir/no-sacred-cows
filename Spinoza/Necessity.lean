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

/-! ### The demonstration of P33: a different God would exist as well

Latin (Gebhardt, <https://www.thelatinlibrary.com/spinoza.html>): "Si itaque res
alterius naturae potuissent esse ... ergo Dei etiam natura alia posset esse quam
jam est ac proinde (per propositionem 11) illa etiam deberet existere et
consequenter duo vel plures possent dari Dii, quod (per corollarium I propositionis
14) est absurdum." So `NatureNecessary` is not a premise of the demonstration but
its conclusion, got from P11 and P14. -/

/-- Which divine natures are instantiated in which worlds. -/
structure Gods where
  World : Type
  Nature : Type
  isGod : World → Nature → Prop

variable (G : Gods)

/-- P11 read across worlds: a divine nature instantiated in some world is
instantiated in every world ("illa etiam deberet existere"). -/
def PossibleGodExists : Prop := ∀ n, (∃ w, G.isGod w n) → ∀ v, G.isGod v n

/-- P14, corollary I: in each world there is one God. -/
def OneGod : Prop := ∀ w n m, G.isGod w n → G.isGod w m → n = m

variable {G}

/-- The demonstration: at two worlds with Gods of natures n and m, n exists at the
second world too (P11), beside m; P14 makes them one. -/
theorem nature_necessary_from_p11_p14 (p11 : PossibleGodExists G) (p14 : OneGod G)
    {w v : G.World} {n m : G.Nature} (hn : G.isGod w n) (hm : G.isGod v m) : n = m :=
  p14 v n m (p11 n ⟨w, hn⟩ v) hm

/-- With P11 read only within a world (the God of a world exists there), each world
can have its own one God. P14 holds in each world and the nature is not
necessary. The cross-world reading of P11 is what the demonstration needs, and
it is the step of the ontological argument itself. -/
theorem p33_demonstration_needs_cross_world_p11 :
    ∃ G : Gods, OneGod G ∧ (∀ w, ∃ n, G.isGod w n) ∧ ¬ PossibleGodExists G ∧
      ∃ w v n m, G.isGod w n ∧ G.isGod v m ∧ n ≠ m :=
  ⟨⟨Bool, Bool, fun w n => w = n⟩, fun _ _ _ hn hm => hn.symm.trans hm,
   fun w => ⟨w, rfl⟩, fun h => Bool.noConfusion (h false ⟨false, rfl⟩ true),
   false, true, false, true, rfl, rfl, Bool.noConfusion⟩

end Spinoza
