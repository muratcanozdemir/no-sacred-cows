/-! Whether laws can be willed together is not settled by trying them a few at a
time. -/

namespace Kant.Union

def Together {W I : Type} (law : I → W → Prop) (chosen : List I) : Prop :=
  ∃ w, ∀ i ∈ chosen, law i w

/-- For every `n` there are `n + 1` laws such that any choice leaving one out can
be kept together, and all of them cannot. Law `i` says: not world `i`. -/
theorem parts_refutes_whole (n : Nat) :
    (∀ chosen : List (Fin (n + 1)), (∃ i, i ∉ chosen) → Together (fun i w => w ≠ i) chosen) ∧
      ¬ Together (fun i w => w ≠ i) (List.finRange (n + 1)) :=
  ⟨fun _ ⟨i, out⟩ => ⟨i, fun _ hj e => out (e ▸ hj)⟩,
    fun ⟨w, h⟩ => h w (List.mem_finRange w) rfl⟩

end Kant.Union
