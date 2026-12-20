import Justification.Basic
/-! The desire that remains after baptism: Trent V, canon 5 (from the Latin);
Apology II §§35 to 45 (English); Joint Declaration §§29 and 30. -/

namespace Justification.Sin

structure Desire where
  contraryToGod : Prop
  consented : Prop
  imputed : Prop

/-- What the Apology, §29 and §30 can all say of it: it contradicts God, needs no
consent to be there, and does not condemn the justified. -/
structure Common (d : Desire) : Prop where
  contrary : d.contraryToGod
  unconsented : ¬ d.consented
  not_imputed : ¬ d.imputed

/-- "Sin" as what contradicts God (§29: "as such truly sin"). -/
def broad (d : Desire) : Prop := d.contraryToGod

/-- "Sin" with "a personal element" (§30). -/
def strict (d : Desire) : Prop := d.contraryToGod ∧ d.consented

/-- Canon 5, second part: it condemns holding that the desire is truly and
properly sin. Its first part, on guilt being "only not imputed", is about what
baptism removes and is not modelled. -/
def Canon5 (truly : Desire → Prop) (d : Desire) : Prop := truly d

def remaining : Desire := ⟨True, False, False⟩

theorem common_holds : Common remaining := ⟨trivial, id, id⟩

theorem under_canon5_broad : FallsUnder Common (Canon5 broad) :=
  ⟨⟨_, common_holds⟩, fun _ h => h.contrary⟩

theorem clear_of_canon5_strict : ClearOf Common (Canon5 strict) :=
  ⟨⟨_, common_holds⟩, fun _ h c => h.unconsented c.2⟩

end Justification.Sin
