import Kant.Willing

/-! Groundwork, Akademie IV 424 (German read): one who makes an exception of
himself does not contradict himself unless the whole is weighed "aus einem und
demselben Gesichtspunkte, nämlich der Vernunft". Viewed once from reason and once
from a will "durch Neigung afficirt", "ist wirklich hier kein Widerspruch, wohl
aber ein Widerstand der Neigung (antagonismus)", which turns universality
(universalitas) into mere generality (generalitas).

So the step of the second Section (¶79) that the exception-maker "cannot will"
the law without contradiction holds for one standpoint, and fails if the will
is split between two. Abbott (¶79) gives the contradiction; the German adds the
condition. -/

namespace Kant.Standpoints

variable {A : Type}

/-- The two standpoints from which one action is viewed. -/
inductive Standpoint | reason | inclination

/-- A world says who keeps the rule. A volition is the set of worlds it
accepts. A will gives each standpoint its volitions. -/
abbrev World (A : Type) := A → Prop
abbrev Will (A : Type) := Standpoint → (World A → Prop) → Prop

/-- Weighed from one standpoint, the will contradicts itself when it holds two
volitions there that no world meets together. -/
def SelfContradictory (w : Will A) (s : Standpoint) : Prop :=
  ∃ p q, w s p ∧ w s q ∧ Willing.Contradicts p q

/-- Antagonism: no standpoint contradicts itself, but what one wills and what
the other wills cannot be had together. -/
def Antagonism (w : Will A) : Prop :=
  (∀ s, ¬ SelfContradictory w s) ∧
    ∃ p q, w .reason p ∧ w .inclination q ∧ Willing.Contradicts p q

/-- The premise ¶79 needs and Akademie IV 424 states: the law and the exception
are both willed from one standpoint. -/
def OneStandpoint (w : Will A) (me : A) : Prop :=
  ∃ s, w s (fun x => ∀ a, x a) ∧ w s (fun x => ¬ x me)

/-- From one standpoint, willing the law for all and an exception for oneself
is a contradiction in the will. This is §II ¶79, stated of a will. -/
theorem one_standpoint_contradicts (w : Will A) (me : A) (h : OneStandpoint w me) :
    ∃ s, SelfContradictory w s := by
  obtain ⟨s, hl, he⟩ := h
  exact ⟨s, _, _, hl, he, fun ⟨x, hx, hn⟩ => hn (hx me)⟩

/-- Reason wills the law for all; inclination wills the exception for oneself
and the law for everyone else. -/
def split (me : A) : Will A
  | .reason, p => p = (fun x => ∀ a, x a)
  | .inclination, p => p = (fun x => ¬ x me ∧ ∀ a, a ≠ me → x a)

/-- Two standpoints: all the volitions are consistent within each, yet reason and
inclination pull apart. There is no contradiction in the will, only
antagonism (IV 424). -/
theorem split_antagonism (me : A) : Antagonism (split me) := by
  refine ⟨?_, _, _, rfl, rfl, fun ⟨x, hx, hn, _⟩ => hn (hx me)⟩
  intro s ⟨p, q, hp, hq, hc⟩
  cases s
  · simp only [split] at hp hq
    subst hp; subst hq
    exact hc ⟨fun _ => True, fun _ => trivial, fun _ => trivial⟩
  · simp only [split] at hp hq
    subst hp; subst hq
    exact hc ⟨fun a => a ≠ me, ⟨fun h => absurd rfl h, fun _ h => h⟩,
      ⟨fun h => absurd rfl h, fun _ h => h⟩⟩

/-- So the exception-maker is not self-contradictory: law and exception are not
both willed from a single standpoint. -/
theorem exception_needs_one_standpoint (me : A) : ¬ OneStandpoint (split me) me := by
  intro ⟨s, hl, he⟩
  cases s
  · simp only [split] at hl he
    have := congrFun he (fun _ => True)
    simp at this
  · simp only [split] at hl he
    have := congrFun hl (fun _ => True)
    simp at this

end Kant.Standpoints
