import Spinoza.Ledger
import Spinoza.Necessity

/-! Other readings of A4, A5 and P16, and what changes under each. -/

namespace Spinoza

variable {W : World}

/-! ### A4 read in both directions -/

/-- Then P7 needs no premise that everything has a cause: D3 is enough. -/
theorem p7_from_converse (conv : ConceptionIsCausal W) {s : W.Thing}
    (hs : Substance W s) : W.causes s s :=
  conv s s hs.2.1

/-- The stronger reading is satisfiable, and modes there still cause nothing,
so P36 still does not follow. -/
theorem both_directions_p36_fails :
    CausalAxiom (cosmos Unit) ∧ ConceptionIsCausal (cosmos Unit) ∧
    ¬ ∃ y, (cosmos Unit).causes (some ()) y :=
  ⟨fun _ _ h => h, fun _ _ h => h,
   fun ⟨_, h⟩ => Option.some_ne_none () h⟩

/-! ### A5: what counts as "in common"? -/

/-- If any property counts, any two things have something in common, so the
antecedent of P3 is never met. -/
theorem anything_in_common (x y : W.Thing) :
    ∃ P : W.Thing → Prop, P x ∧ P y :=
  ⟨fun _ => True, trivial, trivial⟩

/-! ### P16 read as "everything conceivable exists" -/

def Full (F : Frame) (conceivable : F.Mode → Prop) : Prop :=
  ∀ w m, F.existsIn w m ↔ conceivable m

/-- This gives P33 at once. -/
theorem full_necessitarian {F : Frame} {c : F.Mode → Prop} (h : Full F c) :
    Necessitarian F :=
  fun w v m => (h w m).trans (h v m).symm

/-- But two conceivable modes that exclude each other rule it out. -/
theorem full_excludes_rivals {F : Frame} {c : F.Mode → Prop} (w : F.World)
    {a b : F.Mode} (ha : c a) (hb : c b)
    (rivals : ¬ (F.existsIn w a ∧ F.existsIn w b)) : ¬ Full F c :=
  fun h => rivals ⟨(h w a).mpr ha, (h w b).mpr hb⟩

end Spinoza
