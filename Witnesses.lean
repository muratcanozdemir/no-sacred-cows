import Spinoza
import Hume
import Kant
import Descartes
import Leibniz
import Berkeley
import Locke
import Anselm
import Avicenna
import Aquinas
import Clarke
import Paley
import Godel
import Justification
import Trinity
import Eucharist
import Baptism
import Predestination
import Fragmentation
import Consciousness
import Responsibility
import Lean

/-! Hand-written models for `Models.lean`, where its search finds none.

`witness T := ⟨...⟩` takes values for every variable of the theorem `T` and a proof of each of
its hypotheses, in the order `T` binds them, and ends with `trivial`. -/

open Lean Meta Elab Term Command

namespace Models

/-- `∃ x₁ … xₙ, True` over every variable and hypothesis of `type`. -/
def statement (type : Expr) : MetaM Expr :=
  forallTelescope type fun xs _ => do
    let mut body := Lean.mkConst ``True
    for x in xs.reverse do
      let t ← inferType x
      let u ← getLevel t
      body := mkApp2 (Lean.mkConst ``Exists [u]) t (← mkLambdaFVars #[x] body)
    return body

/-- The premises of the theorem `n`, with every universe set to the lowest. -/
def premisesOf (n : Name) : MetaM Expr := do
  let info ← getConstInfo n
  statement (info.type.instantiateLevelParams info.levelParams
    (info.levelParams.map fun _ => Level.zero))

elab "witness " n:ident " := " t:term : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let goal ← premisesOf name
  let v ← elabTermEnsuringType t goal
  synthesizeSyntheticMVarsNoPostponing
  let goal ← instantiateMVars goal
  addDecl <| .thmDecl
    { name := `Witnesses ++ name, levelParams := [], type := goal, value := ← instantiateMVars v }

/-! ### Responsibility -/

-- One player choosing among three outcomes.
witness Responsibility.Hands.dictatorial :=
  ⟨1, fun _ => Fin 3, Fin 3, Responsibility.Hands.Chooser.game, Responsibility.Hands.Chooser.ranking,
    Responsibility.Hands.Chooser.premises.1, Responsibility.Hands.Chooser.premises.2.1,
    Responsibility.Hands.Chooser.premises.2.2.1, Responsibility.Hands.Chooser.premises.2.2.2, trivial⟩

end Models

/-! ### Spinoza -/

/-- One substance, `true`, and one other thing, in and conceived through it. -/
def oneSubstance : Spinoza.World :=
  ⟨Bool, Unit, fun _ y => y = true, fun _ y => y = true, fun a b => a = true ∧ b = false,
    fun _ _ => True⟩

theorem onlyTrue : ∀ s, Spinoza.Substance oneSubstance s → s = true := fun _ h => h.1

witness Spinoza.no_substantial_parts :=
  ⟨oneSubstance, true, false, onlyTrue, Bool.false_ne_true, trivial⟩

witness Spinoza.p16_infinitely :=
  ⟨⟨Nat, Nat, fun m a => m = a, fun _ => True, fun _ => True⟩,
    ⟨id, fun _ _ h => h, fun _ => trivial⟩, fun a => ⟨a, trivial, rfl⟩,
    fun _ _ _ h₁ h₂ => h₁.symm.trans h₂, trivial⟩

/-- One attribute, `false`, from which one infinite mode, `true`, follows. -/
def oneMode : Spinoza.Flow :=
  ⟨Bool, fun b => b = false, fun b => b = true, fun p m => p = false ∧ m = true⟩

witness Spinoza.p23 :=
  ⟨oneMode, fun _ hm => ⟨false, ⟨rfl, hm⟩, Or.inl rfl⟩,
    ⟨fun _ => ⟨_, fun _ hy => ⟨_, fun _ hz =>
      absurd (hz.2.symm.trans hy.1) (by decide)⟩⟩⟩, true, rfl, trivial⟩

witness Spinoza.p24 :=
  ⟨oneSubstance, fun x => x = true,
    fun _ _ hx h => absurd (h.2.symm.trans hx) (by decide),
    true, false, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h, trivial⟩

witness Spinoza.p31 :=
  ⟨oneSubstance, true, false, onlyTrue,
    fun x => match x with
      | true => Or.inl ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩
      | false => Or.inr ⟨true, ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩,
          Bool.false_ne_true, rfl, rfl⟩,
    Bool.false_ne_true, trivial⟩

witness Spinoza.p33_garrett :=
  ⟨⟨Bool, Unit, Unit, fun _ => (), fun _ _ => True⟩, fun S => ∀ m, S m, fun _ _ => trivial,
    fun _ _ hS hT m => ⟨fun _ => hT m, fun _ => hS m⟩, trivial⟩

/-- Ideas without a first one: each is had through the next. -/
def chain : Spinoza.Intellect := ⟨Nat, fun p i => p = i + 1⟩

theorem chain_up {p i : chain.Idea} (h : Spinoza.Prior chain p i) : Nat.lt i p := by
  induction h with
  | step e => exact e ▸ Nat.lt_succ_self _
  | more _ e ih => exact Nat.lt_trans (e ▸ Nat.lt_succ_self _) ih

witness Spinoza.no_adequate :=
  ⟨chain, fun _ => True, fun i _ => ⟨Nat.succ i, trivial, rfl⟩, fun _ h => Nat.lt_irrefl _ (chain_up h),
    fun i => i = (0 : Nat), [(0 : Nat)], fun _ h => h ▸ List.mem_cons_self, (0 : Nat), trivial,
    trivial⟩

witness Spinoza.p38_not_from_particulars :=
  ⟨chain, fun _ => True, fun i _ => ⟨Nat.succ i, trivial, rfl⟩, fun _ h => Nat.lt_irrefl _ (chain_up h),
    fun i => i = (0 : Nat), [(0 : Nat)], fun _ h => h ▸ List.mem_cons_self, (1 : Nat), (0 : Nat),
    trivial, rfl, trivial⟩

witness Spinoza.E5.p38 :=
  ⟨id, id, fun a => 2 - a, fun _ => 2, fun _ => rfl, fun _ => rfl, 0, 1, rfl,
    (by decide : (0 : Nat) < 1), (by decide : (1 : Nat) ≤ 2), trivial⟩

-- the same mind as for `no_adequate`, under each proposition that restates it
witness Spinoza.E2.p24 := Witnesses.Spinoza.no_adequate
witness Spinoza.E2.p25 := Witnesses.Spinoza.no_adequate
witness Spinoza.E2.p27 := Witnesses.Spinoza.no_adequate
witness Spinoza.E2.p30 := Witnesses.Spinoza.no_adequate
witness Spinoza.E2.p31 := Witnesses.Spinoza.no_adequate

witness Spinoza.E2.p11 :=
  ⟨Unit, fun _ => True, fun _ => False, fun _ => False, fun _ => True,
    fun _ => Or.inr (Or.inr trivial), fun _ _ h => h, fun _ _ h => h, (), trivial, trivial⟩

witness Spinoza.E2.p35 :=
  ⟨False, False, True, True, fun _ => Or.inr (Or.inr trivial), id, fun _ h => h, trivial, trivial⟩

witness Spinoza.E3.p51_from_bodies :=
  ⟨Bool, Bool, Unit, Bool, id, fun c _ => c, fun m _ => m, fun _ _ => rfl, true, false, (),
    (by decide : true ≠ false), trivial⟩

theorem stays : ∀ n, (⟨Unit, (), fun _ => some ()⟩ : Spinoza.Alone).at_ n = some () := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Spinoza.Alone.at_, ih, Option.bind_some]

witness Spinoza.E3.p8 :=
  ⟨⟨Unit, (), fun _ => some ()⟩, fun n => by rw [stays n]; rfl, trivial⟩

witness Spinoza.E4.p14 :=
  ⟨Unit, fun _ => True, fun _ => False, fun _ => True, fun _ h => h.elim,
    fun _ _ => Or.inr trivial, (), trivial, trivial⟩

witness Spinoza.E4.p4 :=
  ⟨Unit, Bool, fun _ _ => True, fun c => c = true, fun c => c = false, Unit, fun _ _ => True, (),
    False, False, False, False, fun _ h h' => Bool.noConfusion (h.symm.trans h'),
    fun u => (u () false trivial rfl).elim, fun h => h.elim, ⟨(), trivial⟩, id, id, id, trivial⟩

witness Spinoza.E4.p5 := ⟨fun _ o => o, fun _ => ⟨0, 1, Nat.zero_ne_one⟩, 0, trivial⟩

witness Spinoza.E4.p56 :=
  ⟨fun a => if a = 0 then 1 else 0, fun a => if a = 0 then 0 else 1,
    fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb],
    0, fun a h => by simp [h], 1, Nat.one_ne_zero, trivial⟩

witness Spinoza.E5.p12 :=
  ⟨fun a => a = 0, fun a => if a = 0 then 1 else 0, fun a => if a = 0 then 1 else 0,
    fun a b (ha : a = 0) (hb : ¬ b = 0) => by simp [ha, hb], fun _ _ h => h, 0, 1, rfl,
    Nat.one_ne_zero, trivial⟩

witness Spinoza.E5.p3c :=
  ⟨fun a => min a 1, fun a => 1 - min a 1, 1, fun a => by show 1 - min a 1 + min a 1 = 1; omega,
    0, 1, (by decide : min 0 1 < min 1 1), trivial⟩

witness Spinoza.E5.p40c :=
  ⟨fun a => if a = 1 then 1 else 0, 1, 0, fun a => a = 1, rfl, Nat.zero_ne_one,
    fun a b (ha : a = 1) (hb : ¬ b = 1) => by simp [ha, hb], trivial⟩

witness Spinoza.E5.p6 :=
  ⟨2, 2, 1, 0, rfl, by decide, by decide, fun a => 2 - a, id, (by decide : 2 - 2 < 2 - 1),
    fun a b (h : 2 - a < 2 - b) => (by show b < a; omega), trivial⟩

witness Spinoza.E5.p8 :=
  ⟨List.length, List.length, fun _ _ _ => Nat.lt_succ_self _, fun _ _ h => h, 1, [],
    Nat.one_pos, trivial⟩

witness Spinoza.p1_prior :=
  ⟨oneSubstance, true, false, ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩,
    ⟨Bool.false_ne_true, rfl, rfl⟩, trivial⟩

/-- Two substances with an attribute each, and nothing caused. -/
def two : Spinoza.World := ⟨Bool, Bool, Eq, Eq, fun _ _ => False, Eq⟩

theorem twoSubstances (s : Bool) : Spinoza.Substance two s :=
  ⟨rfl, rfl, fun _ h => Eq.symm h, fun _ h => Eq.symm h⟩

witness Spinoza.p2 :=
  ⟨two, true, false, twoSubstances _, twoSubstances _, (by decide : true ≠ false), trivial⟩

witness Spinoza.p3 :=
  ⟨two, true, false, fun _ _ h => h.elim, twoSubstances _, (by decide : true ≠ false), trivial⟩

witness Spinoza.p3_general :=
  ⟨two, fun _ _ h => h.elim, fun _ _ h n => absurd h n, true, false, (by decide : true ≠ false),
    fun ⟨_, h, h'⟩ => Bool.noConfusion (Eq.trans h h'.symm), trivial⟩

/-! ### Hume, Kant, Descartes, Berkeley, Locke -/

witness Hume.D.some_demand_splits := ⟨3, Nat.le_refl _, by decide, trivial⟩

-- Degenerate of necessity: the premises imply that neither impression resembles.
witness Hume.Mo.no_archetype_for_the_kind :=
  ⟨Bool, Unit, Unit, ⟨(), fun _ _ => False, fun h _ => h.elim⟩, fun _ => (),
    fun _ _ _ => Iff.rfl, false, true, Bool.false_ne_true, rfl, trivial⟩

witness Hume.Rf.revision_keeps_the_answer :=
  ⟨2, 92, by decide, by decide, trivial⟩

witness Hume.H5.a2 := ⟨Bool, true, false, true, Or.inr rfl, by decide, trivial⟩

witness Kant.K1.a12 :=
  ⟨Bool, fun s => s = true, true, false, fun s => by cases s <;> simp, Bool.false_ne_true,
    ⟨true, rfl⟩, trivial⟩

witness Kant.K1.a4 :=
  ⟨Bool, Unit, fun o _ => if o then 1 else 0, fun o _ => o = true,
    fun o _ h o' => by subst h; cases o' <;> simp, false, true, (), by decide, trivial⟩

witness Kant.K1.a5 :=
  ⟨Bool, fun p => p = true, false, true, ⟨true, rfl⟩, fun _ h => Or.inr h, Bool.false_ne_true,
    trivial⟩

witness Descartes.D3.a21 :=
  ⟨Unit, fun _ => False, fun _ => False, fun _ => True, fun _ => Or.inr (Or.inr trivial), (),
    id, id, trivial⟩

witness Descartes.Minds.jointly_more := ⟨3, 3, Nat.le_refl _, Nat.le_refl _, trivial⟩

witness Berkeley.master :=
  ⟨Unit, Unit, fun _ _ => True, fun w p => p w, fun _ _ h => h, fun _ _ _ _ => trivial,
    fun w _ _ h => ⟨w, h⟩, (), (), trivial⟩

witness Locke.intermittent_person_not_unbroken :=
  ⟨Unit, Unit, Unit, ⟨fun _ => (), fun _ t _ => t ≠ 1⟩, (), ⟨(), by decide⟩,
    fun ⟨_, h⟩ => h rfl, ⟨(), by decide⟩, trivial⟩

witness Hume.H2.a1_needs_health :=
  ⟨Bool, fun p => p = true, fun p => if p then 1 else 0, true, false, rfl, Bool.false_ne_true,
    (by decide : (0 : Nat) < 1), trivial⟩

witness Hume.H5.a6 :=
  ⟨Bool, fun p => p = true, fun p => if p then 1 else 0, 1, fun p => by cases p <;> simp,
    false, true, rfl, Bool.false_ne_true, trivial⟩

witness Hume.H7.a7_text :=
  ⟨Unit, fun _ => True, fun _ => False, fun _ => True, ⟨(), trivial⟩, fun _ _ => Or.inr trivial,
    fun _ h => h.2, trivial⟩

witness Hume.Te.established_gives_sobel := ⟨⟨1, 0, 0, 0⟩, Nat.one_pos, trivial⟩

witness Hume.Te.type_maxim_wrongly_rejects :=
  ⟨100, 100, Nat.le_refl _, Nat.le_refl _, trivial⟩

witness Kant.K2.a6 :=
  ⟨Unit, Unit, fun _ => True, fun p _ => p (), fun _ => True, fun _ _ => trivial, (), (),
    fun _ h => h, trivial, trivial⟩

witness Leibniz.unbounded_exceeds :=
  ⟨fun _ => True, fun n => ⟨n + 1, Nat.lt_succ_self _, trivial⟩, 0, trivial⟩

witness Locke.coincidents_differ_in_kind :=
  ⟨Bool, Bool, Unit, ⟨id, fun _ _ _ => True⟩, fun _ _ _ _ h _ _ => h, true, false, 0, (),
    (by decide : true ≠ false), trivial, trivial, trivial⟩

witness Locke.oak_outlasts_its_masses :=
  ⟨Nat, Unit, fun m _ => m = 0, id, 0, 1, (), rfl, Nat.one_ne_zero, trivial⟩

witness Locke.prince_and_cobbler :=
  ⟨Bool, Bool, Unit, fun _ => (), id, fun _ _ => True, fun a b => a = b, fun _ _ _ => trivial,
    fun _ _ h => h, true, false, rfl, (by decide : true ≠ false), trivial⟩

witness Descartes.D1.a9 :=
  ⟨Unit, Unit, fun _ => (), fun p => p (), (), fun _ h _ _ => h, fun _ => True, trivial, trivial⟩

witness Descartes.D3.a12 :=
  ⟨Bool, fun t => cond t .infinite .finite, fun t => t = true, false, rfl, ⟨true, rfl⟩,
    fun _ h => h ▸ Nat.le_refl _, trivial⟩

witness Berkeley.no_one_settled_idea :=
  ⟨Unit, Bool, fun _ => True, fun _ _ => True,
    fun _ _ => ⟨true, false, trivial, trivial, (by decide : true ≠ false)⟩, (), trivial, trivial⟩

/-! ### Proofs of God -/

witness Anselm.unsurpassed_unique :=
  ⟨Bool, fun x y => x = true ∧ y = false, fun x y => by cases x <;> cases y <;> simp,
    true, true, fun _ h => Bool.noConfusion h.2, fun _ h => Bool.noConfusion h.2, trivial⟩

witness Anselm.has_every_perfection :=
  ⟨Unit, fun _ _ => False, fun P => P = fun _ => True,
    fun _ _ _ h np _ => np (h ▸ trivial), fun _ _ h np => (np (h ▸ trivial)).elim,
    (), fun _ h => h, fun _ => True, rfl, trivial⟩

witness Anselm.fit_needs_compossible :=
  ⟨Unit, fun P => P = fun _ => True, fun _ _ h np => (np (h ▸ trivial)).elim,
    fun _ => True, fun _ => True, rfl, rfl, (), trivial⟩

witness Avicenna.possibles_terminate :=
  ⟨Unit, fun _ _ => False, (), .first (fun ⟨_, h⟩ => h), trivial⟩

witness Aquinas.arrive_at_first :=
  ⟨Unit, fun _ _ => False, (), .first (fun ⟨_, h⟩ => h), trivial⟩

witness Aquinas.first_is_pure_being :=
  ⟨Unit, fun _ _ => False, fun _ => False, fun _ h => h.elim, (), .first (fun ⟨_, h⟩ => h),
    trivial⟩

witness Clarke.source_is_free :=
  ⟨Unit, Bool, fun _ => True, fun _ _ => True,
    fun _ _ => ⟨false, true, Bool.false_ne_true, trivial, trivial⟩, (), trivial, trivial⟩

witness Clarke.weak_psr_is_strong :=
  ⟨Unit, fun _ p w => p w, fun _ _ _ h => h, fun _ _ _ _ h => h.1,
    fun p w h => ⟨p, w, h⟩, trivial⟩

witness Clarke.arbitrary_world_needs_ties :=
  ⟨Bool, fun _ => 0, Bool, id,
    ⟨false, true, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Bool.false_ne_true⟩, trivial⟩

witness Aquinas.bearer_from_derivation :=
  ⟨Unit, fun _ => True, fun _ _ => False, fun _ => .first (fun ⟨_, h⟩ => h), fun _ _ => trivial,
    (), trivial⟩

witness Clarke.freedom_needs_unnecessitating_reason :=
  ⟨Fin 3, 0, fun w => w ≠ 2, fun w => w = 0, ⟨by decide, 2, fun h => h rfl⟩,
    ⟨rfl, fun _ h => h ▸ (by decide : (0 : Fin 3) ≠ 2), fun h =>
      absurd (Eq.mpr (congrFun h 1) (by decide : (1 : Fin 3) ≠ 2)) (by decide)⟩, trivial⟩

-- One world, one being, and as positive whatever that being has: the model of `Godel.consistent`.
witness Godel.a4_iff_possibly_positive :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ h => h, fun _ _ => Iff.rfl, trivial⟩

witness Godel.positive_possible :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ => Iff.rfl,
    fun _ _ _ h e => e () trivial () h, (), fun _ _ => True, trivial, trivial⟩

witness Godel.godlike_essence :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ => Iff.rfl, fun _ _ h _ _ => h,
    (), (), fun _ h => h, trivial⟩

witness Godel.necessarily_god :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ => Iff.rfl,
    fun _ _ _ h e => e () trivial () h, fun _ _ h => h, fun _ _ h _ _ => h,
    fun _ _ e _ _ => ⟨(), e.1⟩, fun _ _ h => h, (), (), trivial, trivial⟩

witness Godel.modal_collapse :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ => Iff.rfl,
    fun _ _ _ h e => e () trivial () h, fun _ _ h => h, fun _ _ h _ _ => h,
    fun _ _ e _ _ => ⟨(), e.1⟩, fun _ _ h => h, fun _ => True, (), trivial, (), trivial, trivial⟩

witness Godel.necessarily_god_a :=
  ⟨Unit, Unit, fun _ _ => True, fun _ φ => φ () (), fun _ _ => True,
    ⟨fun _ => trivial, fun _ _ h => h, fun _ _ _ h _ => h⟩, fun _ _ n p => n p,
    fun _ _ _ h e => e () trivial () trivial h, fun _ _ => ⟨fun h _ _ => h, fun h => h () trivial⟩,
    fun _ _ h _ _ => h,
    fun _ φ e _ _ => ⟨(), trivial, (e φ).mpr (fun _ _ _ _ h => h) () trivial⟩,
    (), (), trivial, trivial⟩

witness Godel.godlike_positive_needs_god :=
  ⟨Bool, fun φ => ∃ x, φ x, fun ⟨_, h⟩ => h, fun _ _ ⟨x, h⟩ s => ⟨x, s x h⟩,
    fun ⟨x, h⟩ => by
      have := h (fun y => y = !x) ⟨!x, rfl⟩
      cases x <;> exact Bool.noConfusion this,
    trivial⟩

witness Godel.short_proof :=
  ⟨Unit, fun φ => φ (), fun _ h => h, id, fun _ _ h s => s () h, trivial⟩

/-! ### Theology -/

witness Predestination.Traditions.catholic_reformed_clash :=
  ⟨⟨False, False, False, False, False, False, False, False, False, False, False⟩,
    fun h => h.elim, trivial⟩

witness Consciousness.Table.first_rule_counts_everything :=
  ⟨[.workspace], [], Consciousness.Table.stone, .workspace, List.mem_singleton.2 rfl,
    (fun _ h => nomatch h), trivial⟩

witness Consciousness.Valence.felt_reads_as_experience :=
  ⟨.workspace, .feltQuality, [], Consciousness.Table.adult,
    ⟨true, false, false, false, false⟩, rfl, trivial⟩

witness Consciousness.Homeostasis.only_the_living_rank :=
  ⟨Consciousness.Table.adult, ⟨true, true⟩, ⟨true, true, true⟩, rfl, rfl, rfl, trivial⟩

witness Consciousness.Joined.never_known_dead :=
  ⟨Consciousness.Joined.experiencePast, .workspace, Consciousness.Joined.corpse, by decide, trivial⟩
witness Consciousness.Joined.higher_brain_is_moral :=
  ⟨.workspace, Consciousness.Joined.adult, ⟨true, false, true⟩, by decide, trivial⟩
witness Consciousness.Joined.past_interests_outlive_the_body :=
  ⟨Consciousness.Table.Theory.workspace, List.mem_cons_self .., trivial⟩
witness Consciousness.Joined.corpse_dead_yet_restricted :=
  ⟨Consciousness.Table.Theory.workspace, List.mem_cons_self .., trivial⟩
-- The body comes to be on the altar, the bread is converted into it and is gone.
witness Eucharist.Conversion.bread_does_not_remain :=
  ⟨Bool, Bool,
    ⟨fun t x p => if x then p = true else p = false ∧ t = false,
      fun t x p => (if x then p = true else p = false ∧ t = false) ∨ (x = true ∧ t = true ∧ p = false),
      fun t x => x = true ∨ t = false, fun y x => y = false ∧ x = true,
      false, true, false, true⟩,
    ⟨by simp, by simp⟩,
    fun x p => by cases x <;> cases p <;> simp,
    ⟨by simp, by simp⟩,
    fun t x p q => by cases x <;> cases p <;> cases q <;> simp,
    fun y x => by cases y <;> simp,
    fun y h => h.1, trivial⟩

witness Eucharist.Words.bread_is_never_body :=
  ⟨⟨fun _ x y => x = y, fun _ => false, true⟩, rfl, fun _ _ _ => Iff.rfl, false, trivial⟩

witness Fragmentation.at_least_seven :=
  ⟨7, Fragmentation.root, fun a => ⟨(Fragmentation.cover a).1, (Fragmentation.cover a).2,
    Fragmentation.seven_suffice a⟩, trivial⟩

witness Trinity.Identity.creedal_is_not_equivalence :=
  ⟨⟨fun _ q => q = 3, fun _ _ => False⟩, fun _ _ => rfl,
    fun _ _ _ hq _ h => absurd (h ▸ hq : Trinity.Identity.Pers 3) (by decide), trivial⟩

/-- Three persons, each from those listed before. -/
def latin : Trinity.Origin.Tri (Fin 3) := ⟨0, 1, 2, fun x y => y < x⟩

witness Trinity.Origin.either_way :=
  ⟨Fin 3, latin, ⟨by decide, by decide, by decide⟩, fun x y _ _ h => by
    show y < x ∨ x < y; omega, trivial⟩

witness Trinity.Origin.filioque_follows :=
  ⟨Fin 3, latin, ⟨by decide, by decide, by decide⟩, fun x y _ _ h => by
    show y < x ∨ x < y; omega, (by decide : ¬ (2 : Fin 3) < 1), trivial⟩

witness Trinity.Origin.nature_ground_absurd :=
  ⟨Fin 3, latin, fun x => Nat.lt_irrefl x.val,
    ⟨(by decide : (0 : Fin 3) < 1), (by decide : (0 : Fin 3) < 2)⟩, trivial⟩

/-- The Son and the Spirit each from the Father alone. -/
def greek : Trinity.Origin.Tri (Fin 3) := ⟨0, 1, 2, fun x y => x ≠ 0 ∧ y = 0⟩

witness Trinity.Origin.unique_cause_denies_filioque :=
  ⟨Fin 3, greek, ⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩, fun _ _ _ h h' => h.2.trans h'.2.symm, trivial⟩
