/-! Three accounts of death, as the President's Council on Bioethics sets them
out (*Controversies in the Determination of Death*, 2008, chapter four), and the
higher-brain account as in the *Stanford Encyclopedia*. -/

namespace Consciousness.Death

structure Patient where
  circulates : Prop
  drivesToBreathe : Prop
  /-- Openness to the world, in the Council's sense. -/
  open_ : Prop
  /-- The capacity for consciousness. -/
  capacity : Prop

/-- The standard kept by those who doubt the neurological one. -/
def Circulatory (p : Patient) : Prop := ¬ p.circulates
/-- The Council's "vital work". -/
def VitalWork (p : Patient) : Prop := ¬ p.open_ ∧ ¬ p.drivesToBreathe
def HigherBrain (p : Patient) : Prop := ¬ p.capacity

/-- Consciousness is a way of being open to the world; not the only one. -/
def ConsciousnessIsOpenness (p : Patient) : Prop := p.capacity → p.open_

/-- A vegetative patient who breathes: the higher-brain account parts from the
other two, whatever is said about openness. -/
theorem vegetative {p : Patient} (c : p.circulates) (d : p.drivesToBreathe)
    (n : ¬ p.capacity) : ¬ Circulatory p ∧ ¬ VitalWork p ∧ HigherBrain p :=
  ⟨fun h => h c, fun h => h.2 d, n⟩

/-- Total brain failure on a ventilator: now the circulatory standard is alone.
The Council's verdict needs the loss of openness, which loss of consciousness
does not give it. -/
theorem brain_failure {p : Patient} (c : p.circulates) (d : ¬ p.drivesToBreathe)
    (o : ¬ p.open_) (n : ¬ p.capacity) :
    ¬ Circulatory p ∧ VitalWork p ∧ HigherBrain p :=
  ⟨fun h => h c, ⟨o, d⟩, n⟩

theorem conscious_is_alive {p : Patient} (link : ConsciousnessIsOpenness p)
    (c : p.capacity) : ¬ VitalWork p ∧ ¬ HigherBrain p :=
  ⟨fun h => h.1 (link c), fun h => h c⟩

/-- Consciousness lost, openness kept: the one-way link allows it. -/
def openNotConscious : Patient := ⟨True, False, True, False⟩

theorem consciousness_not_needed_for_life :
    ConsciousnessIsOpenness openNotConscious ∧ ¬ openNotConscious.capacity ∧
      ¬ VitalWork openNotConscious :=
  ⟨False.elim, id, fun h => h.1 trivial⟩

/-! ### The higher-brain verdict turns on a theory of consciousness

The account says death is loss of the capacity, not which tissue carries it.
Merker (2007), reported by Butlin and others, holds that the cortex is not
needed. -/

structure Brain where
  cortex : Prop
  midbrain : Prop

def Cortical (b : Brain) (p : Patient) : Prop := p.capacity ↔ b.cortex
def Midbrain (b : Brain) (p : Patient) : Prop := p.capacity ↔ b.midbrain

theorem cortex_lost_cortical {b p} (t : Cortical b p) (lost : ¬ b.cortex) : HigherBrain p :=
  fun h => lost (t.1 h)

theorem cortex_lost_midbrain {b p} (t : Midbrain b p) (kept : b.midbrain) :
    ¬ HigherBrain p := fun h => h (t.2 kept)

end Consciousness.Death
