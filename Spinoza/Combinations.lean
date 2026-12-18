import Spinoza.Models
import Spinoza.God

namespace Spinoza

/-! ### Which premise sets give P5? -/

variable (W : World)

def GodExists : Prop := ∃ g, Substance W g ∧ ∀ a, W.has g a

def EveryHasAttr : Prop := ∀ s, Substance W s → ∃ a, W.has s a

/-- No substance's attributes are a proper part of another's. -/
def NoStrictInclusion : Prop :=
  ∀ s t, Substance W s → Substance W t →
    (∀ a, W.has s a → W.has t a) → ∀ a, W.has t a → W.has s a

/-- A reading of "conceived through a alone": `same a s t` says that nothing
visible under `a` tells s from t. The first conjunct says sharing `a` leaves
nothing to tell them apart, the second that this suffices for identity. -/
def ConceivedAlone (same : W.Attr → W.Thing → W.Thing → Prop) : Prop :=
  (∀ s t a, Substance W s → Substance W t → W.has s a → W.has t a → same a s t) ∧
  (∀ s t a, Substance W s → Substance W t → same a s t → W.has s a → W.has t a → s = t)

variable {W : World}

/-- One attribute each is the stronger repair. -/
theorem shareAll_of_oneAttribute (h1 : OneAttribute W) : ShareOneShareAll W := by
  intro s t a hs ht hsa hta b
  constructor
  · intro hsb; rw [← h1 s a b hs hsa hsb]; exact hta
  · intro htb; rw [← h1 t a b ht hta htb]; exact hsa

/-- With no constraint on `same`, splitting P5 this way adds nothing to it. -/
theorem conceivedAlone_iff_p5 :
    (∃ same, ConceivedAlone W same) ↔ NoSharedAttribute W := by
  constructor
  · intro ⟨_, hi, hid⟩ s t a hs ht hsa hta
    exact hid s t a hs ht (hi s t a hs ht hsa hta) hsa hta
  · intro h5
    exact ⟨fun a s t => W.has s a ∧ W.has t a,
      fun _ _ _ _ _ hsa hta => ⟨hsa, hta⟩,
      fun s t a hs ht _ hsa hta => h5 s t a hs ht hsa hta⟩

/-- Monism without going through P5. -/
theorem monism_of_god (hd : AttrDiscernible W) (hg : GodExists W)
    (hn : NoStrictInclusion W) : ∀ s t, Substance W s → Substance W t → s = t := by
  obtain ⟨g, sg, all⟩ := hg
  have key : ∀ s, Substance W s → s = g := fun s hs =>
    hd s g hs sg (fun a => ⟨fun _ => all a, hn s g hs sg (fun b _ => all b) a⟩)
  intro s t hs ht
  rw [key s hs, key t ht]

theorem p5_of_god (hd : AttrDiscernible W) (hg : GodExists W)
    (hn : NoStrictInclusion W) : NoSharedAttribute W :=
  fun s t _ hs ht _ _ => monism_of_god hd hg hn s t hs ht

/-- But once God is granted, that premise is no weaker than P5. -/
theorem noStrictInclusion_iff_p5 (hd : AttrDiscernible W) (hg : GodExists W)
    (he : EveryHasAttr W) : NoStrictInclusion W ↔ NoSharedAttribute W := by
  refine ⟨p5_of_god hd hg, fun h5 s t hs ht _ a ha => ?_⟩
  obtain ⟨g, sg, all⟩ := hg
  have es := p14 h5 sg all he s hs
  have et := p14 h5 sg all he t ht
  rw [es, ← et]; exact ha

/-! Leibniz's world has no proper inclusions, so God is doing real work above. -/

theorem leibniz_noStrictInclusion : NoStrictInclusion leibniz := by
  intro s t _ _ h b hb
  have h0 := h (0 : Fin 3)
  have h2 := h (2 : Fin 3)
  cases s <;> cases t
  · exact hb
  · simp [leibniz] at h0
  · simp [leibniz] at h2
  · exact hb

/-! ### God alone does not give P5: God {0,1} beside a substance {1} -/

def rival : World where
  Thing := Bool
  Attr := Bool
  isIn := Eq
  conceivedThrough := Eq
  causes := fun _ _ => False
  has := fun x a => x = true ∨ a = true

theorem rival_substance (x : rival.Thing) : Substance rival x :=
  ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩

theorem rival_god : GodExists rival :=
  ⟨true, rival_substance _, fun _ => Or.inl rfl⟩

theorem rival_everyHasAttr : EveryHasAttr rival :=
  fun _ _ => ⟨true, Or.inr rfl⟩

theorem rival_discernible : AttrDiscernible rival := by
  intro s t _ _ h
  have h0 := h false
  cases s <;> cases t
  · rfl
  · simp [rival] at h0
  · simp [rival] at h0
  · rfl

theorem rival_refutes_p5 : ¬ NoSharedAttribute rival := by
  intro h
  have e : false = true :=
    h false true true (rival_substance _) (rival_substance _) (Or.inr rfl) (Or.inl rfl)
  exact Bool.noConfusion e

end Spinoza
