import Descartes.Basic

/-! The second Meditation: that I am, what I am, and the wax. -/

namespace Descartes.D2

/-- ¶13. The second thing Descartes would settle for, to know for certain that
nothing is certain, cannot be had: whoever knows it knows something. -/
theorem a1_refutes_second (Knows : Prop → Prop) (factive : ∀ p, Knows p → p) :
    ¬ Knows (∀ p, ¬ Knows p) :=
  fun h => factive _ h _ h

/-- ¶14-15. I was persuaded of something; to be persuaded is to think; what
thinks exists; so I did. -/
theorem a2 {S : Type} (persuaded thinks exists_ : S → Prop)
    (isThought : ∀ s, persuaded s → thinks s) (toThink : ∀ s, thinks s → exists_ s)
    (me : S) (was : persuaded me) : exists_ me :=
  toThink _ (isThought _ was)

/-- Logic alone does not supply the middle step. Where names need not name
anything real, Hamlet thinks and does not exist. -/
theorem a2_needs_presupposition :
    ∃ (thinks exists_ : Bool → Prop) (hamlet : Bool), thinks hamlet ∧ ¬ exists_ hamlet :=
  ⟨fun _ => True, fun s => s = true, false, trivial, Bool.false_ne_true⟩

/-- ¶15. No deceiver can get me to believe falsely that I am. To be deceived I
must believe, and to believe I must be. -/
theorem a3 {W : Type} (believes exists_ : W → Prop) (toThink : SelfVerifying believes exists_) :
    ¬ ∃ w, believes w ∧ ¬ exists_ w :=
  fun ⟨w, b, n⟩ => n (toThink w b)

/-- Without that premise the deceiver can. -/
theorem a3_needs_presupposition :
    ∃ believes exists_ : Bool → Prop, ∃ w, believes w ∧ ¬ exists_ w :=
  ⟨fun _ => True, fun w => w = true, false, trivial, Bool.false_ne_true⟩

/-- ¶15. "Necessarily true each time it is conceived": wherever it is thought, it
is true. -/
theorem a4 {W : Type} (thought exists_ : W → Prop) (h : SelfVerifying thought exists_) :
    ∀ w, thought w → exists_ w :=
  h

/-- It does not follow that I exist of necessity. The thought is true whenever it
occurs, and there are situations in which it does not occur and I am not. -/
theorem a4_refutes_necessary :
    ∃ thought exists_ : Bool → Prop, SelfVerifying thought exists_ ∧ thought true ∧
      ¬ ∀ w, exists_ w :=
  ⟨fun w => w = true, fun w => w = true, fun _ h => h, rfl, fun h => Bool.false_ne_true (h false)⟩

/-- ¶18, read as about what I know: what I am certain of while doubting my body
does not include my body. -/
theorem a5 {W E : Type} (seen : W → E) (body : W → Prop) (now demon : W)
    (same : seen demon = seen now) (none : ¬ body demon) : ¬ Certain seen body now :=
  fun h => none (h demon same)

/-- Read as about what I am, "only a thinking thing" does not follow. I may be
certain that I think and not that I am a body, while the thinker is one. -/
theorem a5_refutes_only :
    ∃ (seen : Bool → Unit) (thinking bodily : Bool → Prop) (actual : Bool),
      Certain seen thinking actual ∧ ¬ Certain seen bodily actual ∧ bodily actual :=
  ⟨fun _ => (), fun _ => True, fun w => w = true, true, fun _ _ => trivial,
    fun h => Bool.false_ne_true (h false rfl), rfl⟩

/-- ¶19. What I am certain of while everything imagined is supposed away does not
rest on anything imagined: it holds in situations where that is absent. -/
theorem a6 {W E : Type} (seen : W → E) (self imagined : W → Prop) (now demon : W)
    (certain : Certain seen self now) (same : seen demon = seen now) (absent : ¬ imagined demon) :
    self demon ∧ ¬ imagined demon :=
  ⟨certain demon same, absent⟩

/-- ¶20-21. If whoever has one of these thoughts has them all, the one who doubts
is the one who understands and desires. -/
theorem a7 {Thought Subject : Type} (owner : Thought → Subject)
    (one : ∀ a b, owner a = owner b) (doubt understand desire : Thought) :
    owner doubt = owner understand ∧ owner understand = owner desire :=
  ⟨one _ _, one _ _⟩

/-- Nothing in the thoughts themselves says who has them. Whatever is read off
the thoughts alone is the same whether one subject has them all or each has its
own, so it cannot report which. -/
theorem a7_not_recoverable {Thought : Type} (content : Thought → Nat) (a b : Thought) (two : a ≠ b)
    [DecidableEq Thought] :
    ¬ ∃ read : (Thought → Nat) → Prop,
      ∀ owner : Thought → Thought, read content ↔ owner a = owner b :=
  fun ⟨_, h⟩ => two ((h id).1 ((h fun _ => a).2 rfl))

/-- ¶21. That I seem to see light is true whenever I take it that I seem to. -/
theorem a8 {W : Type} (seems judges : W → Prop) (reflective : ∀ w, judges w ↔ seems w) :
    SelfVerifying judges seems :=
  fun w h => (reflective w).1 h

/-- ¶23-24. If the wax were known by some quality that the senses give, that
quality would have to last. None does. -/
theorem a9 {Time Quality : Type} (has : Time → Quality → Prop) (before after : Time)
    (changed : ∀ q, has before q → ¬ has after q) : ¬ ∃ q, has before q ∧ has after q :=
  fun ⟨q, h, k⟩ => changed q h k

/-- The senses can follow a thing with no lasting quality: at each step something
is kept, though nothing is kept throughout. -/
theorem a9_refutes_no_sensory :
    ∃ has : Fin 3 → Fin 4 → Prop,
      (∀ q, has 0 q → ¬ has 2 q) ∧ (∃ q, has 0 q ∧ has 1 q) ∧ ∃ q, has 1 q ∧ has 2 q :=
  ⟨fun t q => q.val = t.val ∨ q.val = t.val + 1, by decide, ⟨1, by decide, by decide⟩,
    ⟨2, by decide, by decide⟩⟩

/-- ¶24. No finite stock of pictures holds every one of endlessly many shapes. -/
theorem a10 (pictures : List Nat) : ∃ shape : Nat, shape ∉ pictures := by
  have bound : ∀ l : List Nat, ∀ x ∈ l, x ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · have := ih x hx
        simp; omega
  exact ⟨pictures.sum + 1, fun h => by have := bound _ _ h; omega⟩

/-- A power that pictures by rule, not from a stock, reaches every shape. So the
argument needs that imagination only has a stock. -/
theorem a10_needs_stock : ∃ picture : Nat → Nat, ∀ shape, ∃ n, picture n = shape :=
  ⟨id, fun s => ⟨s, rfl⟩⟩

/-- ¶25-26. The same appearance may come from a man or from a machine under a hat.
So what is taken to be there goes beyond what is seen. -/
theorem a11 {W E : Type} (seen : W → E) (man : W → Prop) (street puppets : W)
    (same : seen puppets = seen street) (machine : ¬ man puppets) : ¬ Certain seen man street :=
  fun h => machine (h puppets same)

/-- ¶27. Seeing, or seeming to see, is thinking; and what thinks is. -/
theorem a12 {S : Type} (sees seems thinks exists_ : S → Prop) (me : S)
    (either : sees me ∨ seems me) (s₁ : ∀ s, sees s → thinks s) (s₂ : ∀ s, seems s → thinks s)
    (toThink : ∀ s, thinks s → exists_ s) : exists_ me :=
  toThink _ (either.elim (s₁ _) (s₂ _))

theorem a12_needs_presupposition :
    ∃ sees exists_ : Bool → Prop, sees false ∧ ¬ exists_ false :=
  ⟨fun _ => True, fun s => s = true, trivial, Bool.false_ne_true⟩

/-- ¶28. More grounds for saying that there is a mind are not more knowledge of
what it is. Every perception of the body below shows again that there is a
perceiver, and none says whether the perceiver is itself bodily; one of them
settles the body's shape. -/
theorem a13_refutes_better_known :
    ∃ (percept : Fin 2 × Bool → Fin 2) (shape : Fin 2 × Bool → Fin 2) (bodily : Fin 2 × Bool → Prop),
      (∀ w v, percept w = percept v → shape w = shape v) ∧
      ∀ w, ¬ Certain percept bodily w ∧ ¬ Certain percept (fun v => ¬ bodily v) w :=
  ⟨Prod.fst, Prod.fst, fun w => w.2 = true, fun _ _ h => h,
    fun w => ⟨fun h => Bool.false_ne_true (h (w.1, false) rfl), fun h => h (w.1, true) rfl rfl⟩⟩

/-- ¶28, with Descartes's measure of "better known": the more attributes of a
thing I know, the better I know it (Second Replies; Principles I.11). Each
attribute of a body that I know shows one of mine, that I perceive it, and I know
that I think besides. -/
theorem a13_by_attributes {Body Mind : Type} (known : List Body) (distinct : known.Nodup)
    (perceiving : Body → Mind) (tells : ∀ a b, perceiving a = perceiving b → a = b)
    (thinking : Mind) (besides : ∀ a, perceiving a ≠ thinking) :
    (thinking :: known.map perceiving).Nodup ∧
      (thinking :: known.map perceiving).length = known.length + 1 :=
  ⟨List.nodup_cons.2
      ⟨fun h => (List.mem_map.1 h).elim fun a ⟨_, e⟩ => besides a e,
        List.pairwise_map.2 (distinct.imp fun h e => h (tells _ _ e))⟩,
    by simp⟩

end Descartes.D2
