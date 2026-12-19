import Locke.Forensic

/-! What was urged against the chapter: Butler (1736), Berkeley (1732), Reid
(1785) and Leibniz's *New Essays*. -/

namespace Locke

/-- Butler: let consciousness count only when it is of one's own past, so that it
presupposes identity. The criterion then holds of *every* identity there could
be, and picks out none. -/
theorem circular_criterion_picks_nothing {α : Type} (P : α → α → Prop)
    (e : Equivalence P) (x y : α) :
    Chain (fun a b => True ∧ P a b) x y ↔ P x y :=
  ⟨fun c => chain_least _ e (fun _ _ h => h.2) c,
    fun p => chain_sufficient _ x y ⟨trivial, p⟩⟩

/-- Reid: an act of consciousness is over at once. If being one person needed one
and the same act at both times, no person would last. -/
theorem same_act_no_persistence {Act : Type} (at_ : Act → Nat)
    {s t : Nat} (ne : s ≠ t) : ¬ ∃ a : Act, at_ a = s ∧ at_ a = t :=
  fun ⟨_, hs, ht⟩ => ne (hs.symm.trans ht)

/-- Duplication (§15's transfer, and Leibniz's two spheres). Two later stages
each recall one earlier stage, at one time and in two places. Sufficiency makes
them one person; so that person is in two places at once. -/
theorem fission_two_places {α Place : Type} {C P : α → α → Prop}
    (e : Equivalence P) (s : Sufficient C P) (time : α → Nat) (place : α → Place)
    {a b c : α} (hb : C b a) (hc : C c a) (t : time b = time c)
    (p : place b ≠ place c) :
    ¬ ∀ x y, P x y → time x = time y → place x = place y :=
  fun one => p (one b c (e.trans (s _ _ hb) (e.symm (s _ _ hc))) t)

/-- Leibniz's two spheres, with "same consciousness" read as consciousness of
the same kind (Reid's fourth point): the twins, far apart at one time, are one
person, and that person is in two places. -/
theorem likeness_puts_one_person_in_two_places {α Content Place : Type}
    {P : α → α → Prop} (content : α → Content)
    (s : ∀ x y, content x = content y → P x y) (time : α → Nat)
    (place : α → Place) {here there : α} (alike : content here = content there)
    (t : time here = time there) (p : place here ≠ place there) :
    ¬ ∀ x y, P x y → time x = time y → place x = place y :=
  fun one => p (one here there (s _ _ alike) t)

end Locke
