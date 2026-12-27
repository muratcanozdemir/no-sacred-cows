/-! Where the body is: the words, the altar and heaven.

The set of sentences that cannot all hold, and the way each tradition's text
leaves it. Aquinas, *Summa* III q.75 a.1 obj. 3 and ad 3, q.76 a.5 (English,
Dominican Fathers): "no body can be in several places at the one time ... Christ's
is a true body, and it is in heaven"; "upon many altars, not as in different
places, but sacramentally". Council of Trent, session 13, ch. 1 (English, translator
not named on the page): Christ "sitteth at the right hand of the Father in heaven,
according to the natural mode of existing, and ... be, in many other places,
sacramentally present to us in his own substance". Formula of Concord, Epitome VII
aff. 5 (4) and negative 11–13; Solid Declaration VII 98–103, 119. Calvin,
*Institutes* IV.17 (Beveridge). Belgic Confession 35; Westminster Confession
XXIX.5, 7. Zwingli, *Account of the Faith* (1530). Confession of Dositheus,
decree 17.

A scene has things and places. `loc x p` is local presence, being in p by one's own
dimensions; `pres x p` is presence in any mode. -/

namespace Eucharist.Presence

structure Scene (X Pl : Type) where
  /-- "x is y", as in "this is my body". -/
  is : X → X → Prop
  loc : X → Pl → Prop
  pres : X → Pl → Prop
  /-- What "this" stands for when the words are said. -/
  this : X
  body : X
  altar : Pl
  heaven : Pl

variable {X Pl : Type}

/-- "is" is identity. -/
def Identity (s : Scene X Pl) : Prop := ∀ x y, s.is x y → x = y

/-- The words are true: this is the body. -/
def Words (s : Scene X Pl) : Prop := s.is s.this s.body

/-- What the words point at is locally on the altar. -/
def ThisOnAltar (s : Scene X Pl) : Prop := s.loc s.this s.altar

/-- Christ's body is locally in heaven (Trent 13.1; Heidelberg 76; Belgic 35; Calvin IV.17). -/
def BodyInHeaven (s : Scene X Pl) : Prop := s.loc s.body s.heaven

/-- A body is locally in one place only (the objection of III.75.1). -/
def OnePlace (s : Scene X Pl) : Prop := ∀ x p q, s.loc x p → s.loc x q → p = q

/-- The altar is not heaven. -/
def Apart (s : Scene X Pl) : Prop := s.altar ≠ s.heaven

/-- The body is truly there, in some mode (Trent canon 1; Epitome VII aff. 1). -/
def RealPresence (s : Scene X Pl) : Prop := s.pres s.body s.altar

/-- The five cannot all hold. -/
theorem five_inconsistent (s : Scene X Pl) (i : Identity s) (w : Words s)
    (a : ThisOnAltar s) (h : BodyInHeaven s) (o : OnePlace s) (d : Apart s) : False := by
  have e : s.this = s.body := i _ _ w
  have a' : s.loc s.body s.altar := e ▸ a
  exact d (o _ _ _ a' h)

/-- With the words true, what they point at on the altar, the body in heaven and the
two places apart, either "is" is not identity or a body is in more than one place. The
exits below give up, in turn, each premise of `five_inconsistent` but two: that the
words are true and that the altar is not heaven. -/
theorem exit_list (s : Scene X Pl) (w : Words s) (a : ThisOnAltar s) (h : BodyInHeaven s)
    (d : Apart s) : ¬ Identity s ∨ ¬ OnePlace s := by
  by_cases i : Identity s
  · right
    intro o
    exact five_inconsistent s i w a h o d
  · left
    exact i

/-- A scene on two things and two places, with the local presence given. -/
def mk (is pres : Bool → Bool → Prop) (this : Bool) (loc : Bool → Bool → Prop) :
    Scene Bool Bool := ⟨is, loc, pres, this, true, false, true⟩

private theorem apart_mk (a b : Bool → Bool → Prop) (t : Bool) (l : Bool → Bool → Prop) :
    Apart (mk a b t l) := Bool.false_ne_true

/-- The body (true) is locally in heaven (true) only; the bread (false) is locally on
the altar (false) only. -/
def home (x p : Bool) : Prop := x = p

private theorem home_one : ∀ x p q : Bool, home x p → home x q → p = q :=
  fun _ _ _ h1 h2 => h1.symm.trans h2

/-- Exit 1: "is" is not identity. Words are about a relation between bread and body. The
Lutheran sacramental union: the bread is the body, the body is present (not locally)
and the bread stays on the altar. All other premises and the real presence hold. -/
theorem exit_union :
    ∃ s : Scene Bool Bool, ¬ Identity s ∧ Words s ∧ ThisOnAltar s ∧ BodyInHeaven s ∧
      OnePlace s ∧ Apart s ∧ RealPresence s :=
  ⟨mk (fun _ _ => True) (fun _ _ => True) false home,
    fun h => absurd (h false true trivial) (by decide), trivial, rfl, rfl,
    home_one, apart_mk _ _ _ _, trivial⟩

/-- Exit 1, memorial reading: "is" is "signifies", and the body is not there in any
mode. Zwingli: "present by the contemplation of faith"; Heidelberg 78; Baptist
Confession 30.5. Nothing else is given up. -/
theorem exit_sign :
    ∃ s : Scene Bool Bool, ¬ Identity s ∧ Words s ∧ ThisOnAltar s ∧ BodyInHeaven s ∧
      OnePlace s ∧ Apart s ∧ ¬ RealPresence s :=
  ⟨mk (fun _ _ => True) (fun x p => x = p) false home,
    fun h => absurd (h false true trivial) (by decide), trivial, rfl, rfl,
    home_one, apart_mk _ _ _ _, fun h => by simp [RealPresence, mk] at h⟩

/-- Exit 2: what the words point at is not locally on the altar. "This" is the body,
which is on the altar "after the manner of substance" and not by its dimensions
(III.76.5), "in a manner of existing which we can scarcely express" (Trent 13.1).
"Is" is identity and the other premises hold. -/
theorem exit_not_local :
    ∃ s : Scene Bool Bool, Identity s ∧ Words s ∧ ¬ ThisOnAltar s ∧ BodyInHeaven s ∧
      OnePlace s ∧ Apart s ∧ RealPresence s :=
  ⟨mk (fun x y => x = y) (fun _ _ => True) true home,
    fun _ _ h => h, rfl, fun h => by simp [ThisOnAltar, mk, home] at h, rfl, home_one, apart_mk _ _ _ _, trivial⟩

/-- Exit 3: a body is in more than one place. Luther in the Solid Declaration VII 103:
"I will not deny that the power of God may accomplish this much that a body might
be in many places at the same time, even in a bodily, comprehensible way";
Dositheus: "one Body of the Lord in many places, and not many". Here "this" is the
body, locally on the altar and in heaven. -/
theorem exit_many_places :
    ∃ s : Scene Bool Bool, Identity s ∧ Words s ∧ ThisOnAltar s ∧ BodyInHeaven s ∧
      ¬ OnePlace s ∧ Apart s ∧ RealPresence s :=
  ⟨mk (fun x y => x = y) (fun _ _ => True) true (fun x _ => x = true),
    fun _ _ h => h, rfl, rfl, rfl, fun h => absurd (h true false true rfl rfl) (by simp),
    apart_mk _ _ _ _, trivial⟩

/-- Exit 4: the body is not locally in heaven. Epitome VII negative 11, and Solid
Declaration VII 119, reject a body "so enclosed and circumscribed" in heaven that it
cannot be at the altar; God's right hand is everywhere (aff. 5 (2)). With "is" as
identity and what the words point at locally on the altar, the body is then locally on
the altar and not in heaven. -/
theorem exit_not_enclosed :
    ∃ s : Scene Bool Bool, Identity s ∧ Words s ∧ ThisOnAltar s ∧ ¬ BodyInHeaven s ∧
      OnePlace s ∧ Apart s ∧ RealPresence s :=
  ⟨mk (fun x y => x = y) (fun _ _ => True) true (fun x p => x = true ∧ p = false),
    fun _ _ h => h, rfl, ⟨rfl, rfl⟩, fun h => absurd h.2 (by decide),
    fun _ _ _ h1 h2 => h1.2.trans h2.2.symm, apart_mk _ _ _ _, trivial⟩

end Eucharist.Presence
