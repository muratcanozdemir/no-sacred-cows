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

/-! ### Hume, Kant, Descartes, Berkeley, Locke -/

witness Hume.D.some_demand_splits := ⟨3, Nat.le_refl _, by decide, trivial⟩

-- Degenerate of necessity: the premises imply that neither impression resembles.
witness Hume.Mo.no_archetype_for_the_kind :=
  ⟨Bool, Unit, Unit, ⟨(), fun _ _ => False, fun h _ => h.elim⟩, fun _ => (),
    fun _ _ _ => Iff.rfl, false, true, Bool.false_ne_true, rfl, trivial⟩

witness Hume.Rf.revision_keeps_the_answer :=
  ⟨2, 95, 92, by decide, by decide, by decide, trivial⟩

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

/-! ### Theology -/

witness Predestination.Traditions.catholic_reformed_clash :=
  ⟨⟨False, False, False, False, False, False, False, False, False, False, False⟩,
    fun h => h.elim, trivial⟩
