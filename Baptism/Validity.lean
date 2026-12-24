/-! When a baptism is valid, and when it is repeated.

Trent baptism II (true water), IV (given by heretics, "with the intention of doing what the
Church doth"), XI (a true baptism is not repeated); sacraments IX (baptism imprints an
indelible character, "on account of which they cannot be repeated"), XI (the minister needs
"the intention at least of doing what the Church does"), XII (a minister in mortal sin still
confers). Dositheus, decree 16: baptism is "performed by the Priest only, or in a case of
unavoidable necessity, by another man, provided he is Orthodox, and has the proper intention".
Westminster XXVIII.2, 7: by "a minister of the gospel, lawfully called"; "but once". -/

namespace Baptism.Validity

/-- What a baptism consists of, as the documents list it. -/
structure Act where
  water : Prop
  formula : Prop
  intention : Prop
  orthodox : Prop
  lawfulMinister : Prop
  mortalSin : Prop

/-- Trent: water, the Trinitarian form, and the intention of doing what the Church does.
Nothing about the minister's state (sacraments XII), nor his orthodoxy (baptism IV). -/
def TrentValid (a : Act) : Prop := a.water ∧ a.formula ∧ a.intention

/-- Dositheus 16: as Trent, and in the lay emergency case the baptizer must be Orthodox. -/
def DositheusValid (a : Act) : Prop := a.water ∧ a.formula ∧ a.intention ∧ a.orthodox

/-- Westminster XXVIII.2: water, form, and a lawfully called minister. Intention is not
mentioned in the chapter. -/
def WestminsterValid (a : Act) : Prop := a.water ∧ a.formula ∧ a.lawfulMinister

/-- Trent sacraments XII: the minister's mortal sin makes no difference to validity. -/
theorem sin_irrelevant (a b : Act) (hw : a.water = b.water) (hf : a.formula = b.formula)
    (hi : a.intention = b.intention) : TrentValid a ↔ TrentValid b := by
  unfold TrentValid; rw [hw, hf, hi]

/-- Trent baptism IV and Dositheus 16 part ways exactly on the heretic who has the intention:
valid for Trent, not for Dositheus. -/
theorem heretic_split : ∃ a : Act, TrentValid a ∧ ¬ DositheusValid a :=
  ⟨⟨True, True, True, False, False, False⟩, ⟨trivial, trivial, trivial⟩,
    fun h => h.2.2.2⟩

/-- Dositheus implies Trent: nothing is valid for Dositheus that is not valid for Trent. -/
theorem dositheus_stronger (a : Act) (h : DositheusValid a) : TrentValid a :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Westminster and Trent also differ: an act with a lawful minister and no intention is
valid for Westminster alone, an act with intention and no lawful minister for Trent alone.
Westminster says nothing on intention; this records only that the chapter lists a different
set of conditions, not that Westminster rejects intention. -/
theorem westminster_trent_differ :
    (∃ a : Act, WestminsterValid a ∧ ¬ TrentValid a) ∧
    (∃ a : Act, TrentValid a ∧ ¬ WestminsterValid a) :=
  ⟨⟨⟨True, True, False, False, True, False⟩, ⟨trivial, trivial, trivial⟩, fun h => h.2.2⟩,
   ⟨⟨True, True, True, False, False, False⟩, ⟨trivial, trivial, trivial⟩, fun h => h.2.2⟩⟩

end Baptism.Validity
