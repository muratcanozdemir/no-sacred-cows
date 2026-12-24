/-! "This is my body": what "this" and "is" must be if the words are to make it so.

Greek: Matthew 26:26 "τοῦτό ἐστιν τὸ σῶμά μου", 1 Corinthians 11:24 (SBLGNT). The
Latin and English: Aquinas, *Summa* III q.78 a.5 (English, Dominican Fathers):
the sentence "possesses the power of effecting the conversion", "the truth of
this expression does not presuppose the thing signified, but makes it"; "this"
stands neither for the bread nor for the body but for "that which is contained in
general under those species". Formula of Concord, Epitome VII, affirmative thesis
2: "on account of the sacramental union, they [bread and wine] are truly the body
and blood of Christ". Heidelberg Catechism, Q&A 78: the bread "is called the body
of Christ in keeping with the nature and language of sacraments".

Two times, before the last word is said (`false`) and after it (`true`). -/

namespace Eucharist.Words

/-- A reading of the sentence. `is t x y` is "x is y" at time `t`; `this t` is what
"this" stands for at `t`; `body` is the body of Christ. -/
structure Reading (X : Type) where
  is : Bool → X → X → Prop
  this : Bool → X
  body : X

variable {X : Type}

/-- Aquinas III.78.5: the words are productive. They are not true before, and true
once said. -/
def Effective (r : Reading X) : Prop :=
  ¬ r.is false (r.this false) r.body ∧ r.is true (r.this true) r.body

/-- "this" stands for the same thing throughout. -/
def Rigid (r : Reading X) : Prop := ∀ t t', r.this t = r.this t'

/-- "is" is identity, at every time. -/
def IsIdentity (r : Reading X) : Prop := ∀ t x y, r.is t x y ↔ x = y

/-- If "this" is rigid and "is" is identity, the sentence has one truth value at
every time, so the words cannot make it true. -/
theorem rigid_identity_not_effective (r : Reading X) (rig : Rigid r)
    (i : IsIdentity r) : ¬ Effective r := by
  rintro ⟨n, p⟩
  apply n
  rw [i] at p ⊢
  exact (rig false true).trans p

/-- The same by what the sentence says: with a rigid "this" and "is" as identity,
the words are true after only if they were true before. -/
theorem true_after_true_before (r : Reading X) (rig : Rigid r) (i : IsIdentity r) :
    r.is true (r.this true) r.body → r.is false (r.this false) r.body := by
  intro p
  rw [i] at p ⊢
  exact (rig false true).trans p

/-- Aquinas's reading: "this" is not rigid. It stands for what is under the species,
the bread before and the body after, and "is" is identity. Consistent, and the
words are effective. Two things: the bread (`false`) and the body (`true`). -/
theorem role_reading_effective :
    ∃ r : Reading Bool, r.body = true ∧ IsIdentity r ∧ ¬ Rigid r ∧ Effective r :=
  ⟨⟨fun _ x y => x = y, fun t => t, true⟩, rfl, fun _ _ _ => Iff.rfl,
    fun h => absurd (h false true) (by decide), by simp, rfl⟩

/-- In that reading "this bread is my body" is false at every time: the bread is
not the body. This is what Aquinas rejects in his second opinion. -/
theorem bread_is_never_body :
    ∀ r : Reading Bool, r.body = true → IsIdentity r → ∀ t, ¬ r.is t false r.body := by
  intro r hb i t h
  rw [i] at h
  rw [hb] at h
  exact absurd h (by decide)

/-- The Lutheran and Zwinglian reading: "this" is rigid (the bread) and "is" is not
identity. It is a relation that begins to hold: the sacramental union (Epitome VII,
aff. 2), or the sign relation of a sacrament (Heidelberg 78). Consistent, and the
words are effective. -/
theorem union_reading_effective :
    ∃ r : Reading Bool, r.body = true ∧ ¬ IsIdentity r ∧ Rigid r ∧ Effective r :=
  ⟨⟨fun t _ _ => t = true, fun _ => false, true⟩, rfl,
    fun h => absurd ((h true false true).mp rfl) (by decide),
    fun _ _ => rfl, by simp, rfl⟩

end Eucharist.Words
