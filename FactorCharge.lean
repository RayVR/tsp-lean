import FactorCuts
import PartitionCharge

/-!
# The partition ratio for one factor

There is a charge on each label. The sum on a shore adds to the size of the cut.
-/

namespace RailBridge

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem factor_charge (C : Equiv.Perm (I × Bool)) (T : Finset (I × Bool))
    (k : ℕ) (tax : I → ℕ) (hbudget : ∑ i, tax i ≤ k)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ T, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      k ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card +
        ∑ i ∈ univ.filter (fun i => g i = true), tax i)
    (P : Finset (I × Bool))
    (hp : ∀ i, portDegree C Pᶜ (i, false) + portDegree C Pᶜ (i, true) = 2)
    (f : I → I) (hf : ∀ j ∈ P ∪ T, f j.1 = f (C j).1) :
    (k : ℝ) * density (fun j => (j.1, (C j).1)) f ≤ 2 := by
  apply partition_charge _ _ _ _ hbudget
  intro v hv hne
  obtain ⟨u, _, rfl⟩ := mem_image.mp hv
  obtain ⟨i, hi⟩ := hne
  let g := fun j => decide (f j = f u)
  have hn : PathSubtour.Nonconstant g := ⟨i, u, by simp [g, hi]⟩
  have he (j) (hj : j ∈ P ∪ T) : g j.1 = g (C j).1 := by simp [g, hf j hj]
  have hs := factor_cut C P hp g (fun j hj => he j (mem_union_left _ hj))
  have h := hcut g hn (fun j hj => he j (mem_union_right _ hj)) hs
  simpa only [g, decide_eq_true_eq] using h

#print axioms factor_charge

end RailBridge
