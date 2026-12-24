/-! Why the bread does not remain, and what remains instead.

Aquinas, *Summa* III q.75 a.2 (English, Dominican Fathers): the body begins to be
in the sacrament, and "a thing cannot be in any place, where it was not
previously, except by change of place, or by the conversion of another thing into
itself". Not by motion: it "would cease to be in heaven", and a body moved
locally cannot be terminated in different places at once. "But what is changed
into another thing, no longer remains." Lateran IV, ch. 1; Trent 13, ch. 4 and
canon 2. Formula of Concord, Epitome VII aff. 2 and 5 (4), negative 1; Solid
Declaration VII 35, 98–103, 108. III q.77 a.1 and a.2 on the accidents. -/

namespace Eucharist.Conversion

/-- Two times, `false` before the words and `true` after. `loc t x p`: x is locally
in p at t. `pres t x p`: present there in any mode. `stays t x`: the substance x is
still there at t. `becomes y x`: y is converted into x. -/
structure Change (X Pl : Type) where
  loc : Bool → X → Pl → Prop
  pres : Bool → X → Pl → Prop
  stays : Bool → X → Prop
  becomes : X → X → Prop
  bread : X
  body : X
  altar : Pl
  heaven : Pl

variable {X Pl : Type}

/-- The body begins to be on the altar. -/
def NewPresence (c : Change X Pl) : Prop :=
  ¬ c.pres false c.body c.altar ∧ c.pres true c.body c.altar

/-- Aquinas's disjunction: what begins to be where it was not, does so by moving
there (leaving where it was) or by something's being converted into it. -/
def TwoWays (c : Change X Pl) : Prop :=
  ∀ x p, ¬ c.pres false x p → c.pres true x p →
    (∃ q, c.loc false x q ∧ ¬ c.loc true x q) ∨ ∃ y, c.becomes y x

/-- The body is locally in heaven before and after (the ascension; Trent 13.1: "always
sitteth at the right hand of the Father in heaven"). -/
def StaysInHeaven (c : Change X Pl) : Prop :=
  c.loc false c.body c.heaven ∧ c.loc true c.body c.heaven

/-- A body is locally in one place only. -/
def OnePlace (c : Change X Pl) : Prop :=
  ∀ t x p q, c.loc t x p → c.loc t x q → p = q

/-- What is converted into something no longer remains. -/
def ConversionConsumes (c : Change X Pl) : Prop :=
  ∀ y x, c.becomes y x → ¬ c.stays true y

/-- The only thing that could become the body is the bread. -/
def OnlyBread (c : Change X Pl) : Prop := ∀ y, c.becomes y c.body → y = c.bread

/-- The bread remains (Epitome VII aff. 2, "the unchanged essence of the bread"). -/
def BreadRemains (c : Change X Pl) : Prop := c.stays true c.bread

/-- III.75.2. -/
theorem bread_does_not_remain (c : Change X Pl) (n : NewPresence c) (w : TwoWays c)
    (h : StaysInHeaven c) (o : OnePlace c) (k : ConversionConsumes c) (b : OnlyBread c) :
    ¬ BreadRemains c := by
  intro r
  rcases w c.body c.altar n.1 n.2 with ⟨q, l, nl⟩ | ⟨y, hy⟩
  · exact nl (o false c.body q c.heaven l h.1 ▸ h.2)
  · exact k y c.body hy (b y hy ▸ r)

/-- Trent's second canon against the Lutheran thesis, in one statement: with the
premises of the argument the bread cannot remain with the body. -/
theorem union_excluded (c : Change X Pl) (n : NewPresence c) (w : TwoWays c)
    (h : StaysInHeaven c) (o : OnePlace c) (k : ConversionConsumes c) (b : OnlyBread c)
    (r : BreadRemains c) : False :=
  bread_does_not_remain c n w h o k b r

/-- Which premise carries the load: if the body does not begin to be there at all
(the Reformed, Zwingli), nothing follows. The argument needs `NewPresence`. -/
theorem no_new_presence_no_argument :
    ∃ c : Change Bool Bool, ¬ NewPresence c ∧ TwoWays c ∧ StaysInHeaven c ∧ OnePlace c ∧
      ConversionConsumes c ∧ OnlyBread c ∧ BreadRemains c :=
  ⟨⟨fun _ x p => x = true ∧ p = true, fun _ x p => x = true ∧ p = true, fun _ _ => True,
      fun _ _ => False, false, true, false, true⟩,
    fun h => absurd h.2.2 (by decide),
    fun _ _ h1 h2 => (h1 h2).elim,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    fun _ _ _ _ h1 h2 => h1.2.trans h2.2.symm,
    fun _ _ h => h.elim, fun _ h => h.elim, trivial⟩

/-- Exit: a third way to begin to be present, which neither moves the body nor converts
anything. Epitome VII aff. 5 (4): "God has and knows of various modes of being in any
place, and not only the one which philosophers call localis"; Solid Declaration VII
100, Luther's second mode, in which Christ "neither occupies nor vacates space". Here
the body begins to be on the altar, stays in heaven, and the bread remains. -/
theorem third_mode :
    ∃ c : Change Bool Bool, NewPresence c ∧ ¬ TwoWays c ∧ StaysInHeaven c ∧ OnePlace c ∧
      ConversionConsumes c ∧ OnlyBread c ∧ BreadRemains c :=
  ⟨⟨fun _ x p => x = true ∧ p = true,
      fun t x p => (x = true ∧ p = true) ∨ (t = true ∧ x = true ∧ p = false),
      fun _ _ => True, fun _ _ => False, false, true, false, true⟩,
    ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all, Or.inr ⟨rfl, rfl, rfl⟩⟩,
    fun w => by
      rcases w true false (fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all)
        (Or.inr ⟨rfl, rfl, rfl⟩) with ⟨q, l, nl⟩ | ⟨y, hy⟩
      · exact nl l
      · exact hy,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    fun _ _ _ _ h1 h2 => h1.2.trans h2.2.symm,
    fun _ _ h => h.elim, fun _ h => h.elim, trivial⟩

/-! ### The accidents

III q.77 a.1: the species "are not subjected in the substance of the bread and wine,
for that does not remain; nor in the substantial form ...; nor in the substance of
Christ's body". Reply 1: "according to the common law of nature for an accident to be
in a subject, still for a special reason, according to the order of grace, the
accidents exist in this sacrament without a subject". a.2: the dimensive quantity is
the subject of the other accidents. Dositheus, decree 17: "under the accidents of the
bread". Solid Declaration VII 108: "accidentia sine subiecto". -/

/-- A sensible quality of the bread, a possible subject for it, and the bread and the
body as the two substances in question. -/
structure Accidents (X : Type) where
  inheres : X → X → Prop
  stays : X → Prop
  accident : X → Prop
  bread : X
  body : X
  species : X

variable {Y : Type}

/-- The common law: every accident that is there inheres in something that is there. -/
def CommonLaw (a : Accidents Y) : Prop :=
  ∀ x, a.accident x → a.stays x → ∃ s, a.stays s ∧ a.inheres x s

/-- The species (the colour, taste, shape) are still there. -/
def SpeciesStay (a : Accidents Y) : Prop := a.accident a.species ∧ a.stays a.species

/-- Nothing else on the altar could be the subject. -/
def OnlyTwoSubjects (a : Accidents Y) : Prop :=
  ∀ x s, a.inheres x s → s = a.bread ∨ s = a.body

/-- The body cannot be the subject of such accidents (77.1). -/
def BodyNotSubject (a : Accidents Y) : Prop := ∀ x, ¬ a.inheres x a.body

/-- The bread is not there. -/
def BreadGone (a : Accidents Y) : Prop := ¬ a.stays a.bread

/-- With the common law, the species cannot remain once the bread is gone. -/
theorem species_need_a_subject (a : Accidents Y) (l : CommonLaw a) (s : SpeciesStay a)
    (t : OnlyTwoSubjects a) (n : BodyNotSubject a) (g : BreadGone a) : False := by
  obtain ⟨u, hu, hi⟩ := l _ s.1 s.2
  rcases t _ _ hi with rfl | rfl
  · exact g hu
  · exact n _ hi

/-- Aquinas's way: the common law is kept except for what God sustains, "through the
Divine power sustaining them" (ad 2). The law is weakened by an exception, and the rest
holds. -/
def LawWithPrivilege (a : Accidents Y) (held : Y → Prop) : Prop :=
  ∀ x, a.accident x → a.stays x → held x ∨ ∃ s, a.stays s ∧ a.inheres x s

theorem privilege_consistent :
    ∃ (a : Accidents Bool) (held : Bool → Prop), LawWithPrivilege a held ∧ SpeciesStay a ∧
      OnlyTwoSubjects a ∧ BodyNotSubject a ∧ BreadGone a ∧ ¬ CommonLaw a :=
  ⟨⟨fun _ _ => False, fun x => x = true, fun _ => True, false, true, true⟩, fun _ => True,
    fun _ _ _ => Or.inl trivial, ⟨trivial, rfl⟩, fun _ _ h => h.elim, fun _ h => h.elim,
    fun h => absurd h (by decide),
    fun l => by
      obtain ⟨s, _, h⟩ := l true trivial rfl
      exact h⟩

/-- The exit of the Lutherans and the Reformed: the bread stays, so the species inhere
in it and the common law holds. -/
theorem bread_stays_law_holds :
    ∃ a : Accidents Bool, CommonLaw a ∧ SpeciesStay a ∧ OnlyTwoSubjects a ∧
      BodyNotSubject a ∧ ¬ BreadGone a :=
  ⟨⟨fun x s => x = true ∧ s = false, fun _ => True, fun x => x = true, false, true, true⟩,
    fun _ h _ => ⟨false, trivial, h, rfl⟩, ⟨rfl, trivial⟩,
    fun x s h => Or.inl h.2, fun x h => by simp at h, fun h => h trivial⟩

end Eucharist.Conversion
