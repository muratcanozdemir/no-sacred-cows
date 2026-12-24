/-! Foreknowledge and necessity: Boethius, Augustine, Aquinas.

Boethius, *Consolation* V, prose 3 (H. R. James's translation, 1897, Gutenberg 14328):
if what God foresees "may not happen at all" then He is deceived, and if He foresees
it only as what "may equally come to pass or not" the foreknowledge "comprehends nothing
certain". Prose 6: God's knowledge is of an eternal present; "we may, however, if we please,
distinguish two necessities--one absolute, the other conditional on knowledge". Augustine,
*City of God* V.9 (Dods): "we do by our free will whatsoever we know and feel to be done by
us only because we will it", although God's foreknowledge is infallible. Aquinas, *Summa* I
q.14 a.13 (English Dominican Fathers): God knows contingents as they are in their presentiality;
"everything that is, while it is, must necessarily be". -/

namespace Predestination.Foreknowledge

/-- A frame with the worlds still open at each world (`open_`), what God foreknows
(`knows`), and a proposition about the future. -/
structure Frame where
  World : Type
  open_ : World → World → Prop
  knows : World → Prop
  p : World → Prop

/-- God's foreknowledge is infallible: what He foreknows is the case. -/
def Factive (F : Frame) : Prop := ∀ w, F.knows w → F.p w

/-- "Necessary now": true at every world still open. -/
def Box (F : Frame) (q : F.World → Prop) (w : F.World) : Prop := ∀ v, F.open_ w v → q v

/-- Boethius V.3, the necessity of the consequence: if He foreknows it, it will be, and this is
necessary in every open world. -/
def ConsequenceNecessary (F : Frame) : Prop := ∀ w, Box F (fun v => F.knows v → F.p v) w

/-- Foreknowledge is a fact about the past, so it is now fixed: whatever world is open from here,
God has foreknown it there too. This is the premise Aquinas's reply to objection 2 and
Boethius's two necessities are about. -/
def HardFact (F : Frame) : Prop := ∀ w v, F.open_ w v → F.knows w → F.knows v

/-- The argument: infallible foreknowledge that is a fact of the past makes the event necessary
now. -/
theorem fatalism_from_hard_foreknowledge (F : Frame) (hf : Factive F) (hh : HardFact F)
    (w : F.World) (hk : F.knows w) : Box F F.p w :=
  fun v hv => hf v (hh w v hv hk)

/-- Boethius's distinction: the necessity of the consequence is not the necessity of the
consequent. Without `HardFact`, infallible foreknowledge and an open future are consistent: a
world that foreknows `p`, with an open alternative where `p` fails (and foreknowledge too). -/
theorem foreknowledge_not_hard :
    ∃ F : Frame, Factive F ∧ ConsequenceNecessary F ∧ ¬ HardFact F ∧
      ∃ w, F.knows w ∧ ¬ Box F F.p w := by
  refine ⟨⟨Bool, fun _ _ => True, fun w => w = true, fun w => w = true⟩, ?_, ?_, ?_, ?_⟩
  · intro w h; exact h
  · intro w v _ h; exact h
  · intro h; have := h true false trivial rfl; exact absurd this (by decide)
  · exact ⟨true, rfl, fun h => absurd (h false trivial) (by decide)⟩

/-- Aquinas q.14 a.13 and Boethius V.6: God's knowing is a seeing of the event as present. Then
"knows p" holds exactly where `p` holds, is infallible and complete, and is not a fact settled
before the event: at a contingent `p` it varies across the open worlds. -/
theorem eternal_seeing_is_factive_complete_and_soft :
    ∃ F : Frame, (∀ w, F.knows w ↔ F.p w) ∧ Factive F ∧ ¬ HardFact F := by
  refine ⟨⟨Bool, fun _ _ => True, fun w => w = true, fun w => w = true⟩, ?_, ?_, ?_⟩
  · intro w; exact Iff.rfl
  · intro w h; exact h
  · intro h; have := h true false trivial rfl; exact absurd this (by decide)

/-- The two necessities (V.6): "if He sees it, it is" holds at every world in which He sees it,
which is `Factive`; it gives the necessity of the event only given `HardFact`. -/
theorem conditional_necessity_needs_hard_fact (F : Frame) (hf : Factive F) :
    (∀ w, F.knows w → F.p w) ∧ (HardFact F → ∀ w, F.knows w → Box F F.p w) :=
  ⟨hf, fun hh w hk => fatalism_from_hard_foreknowledge F hf hh w hk⟩

end Predestination.Foreknowledge
