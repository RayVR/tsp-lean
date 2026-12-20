import SwitchPrice
import CycleMatching

/-!
# The mean cost of the switches and bridges

A matched rail pays for its two ports. Each port has frequency one fifth.
-/

namespace CircuitSwitch
open Finset

variable {J E I : Type} [Fintype J] [Nonempty J] [Fintype E] [DecidableEq E] [Fintype I]

theorem bridge_matching (p : (E × Bool) ≃ (I × Fin 5)) (M : J → Finset E) (a : J → I → Fin 5)
    (hm : ∀ j i k, (p.symm (i,k)).1 ∈ M j ↔ k = a j i)
    (hf : ∀ e, 5 * (univ.filter fun j => e ∈ M j).card = Fintype.card J)
    (w : E → ℝ) (s : I → Fin 5 → ℝ) :
    ∃ j, (∑ e ∈ M j, w e) + (∑ i, bridgeCharge (s i) (a j i)) ≤
      1/5 * (∑ e, w e) + 2/3 * ∑ i, ∑ k, s i k := by
  let t (x : I × Fin 5) := bridgeCharge (s x.1) x.2
  let v (e : E) := t (p (e, true)) + t (p (e, false))
  have hsum : (∑ e, v e) = ∑ i, ∑ k, bridgeCharge (s i) k := by
    have h := Equiv.sum_comp p t
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
    exact h
  have hsel (j : J) : (∑ e ∈ M j, v e) = ∑ i, bridgeCharge (s i) (a j i) := by
    have h := Equiv.sum_comp p (fun x => if (p.symm x).1 ∈ M j then t x else 0)
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, hm j,
      ← ite_add_zero, sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_mem, univ_inter] at h
    exact h
  obtain ⟨j, hj⟩ := CyclePorts.cheap_of_uniform M hf (fun e => w e + v e)
  rw [sum_add_distrib, hsel j, sum_add_distrib (s := univ) (f := w) (g := v), hsum] at hj
  have h := sum_le_sum (s := univ) fun i _ => bridgeCharge_sum (s i)
  rw [← mul_sum, ← mul_sum] at h
  refine ⟨j, ?_⟩
  norm_num at hj
  linarith

#print axioms bridge_matching

end CircuitSwitch
