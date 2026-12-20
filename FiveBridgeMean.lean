import BridgeCriterion
import FiveBridges
import FiveSchedule

/-!
# A common schedule for a list of perfect matchings

Each matching has the same number of rows. A port may have a nonuniform frequency.
The local test uses only the frequency at each port and the sum for adjacent ports.
-/

namespace CircuitSwitch
open Finset RailBridge

variable {J E I : Type} [Fintype J] [Nonempty J]

theorem bridge_mean (a : J → Fin 5) (p : Fin 5 → ℝ)
    (hf : ∀ k, ((univ.filter fun j => a j = k).card : ℝ) = Fintype.card J * p k)
    (hc : ∀ k, p k ≤ 1/3)
    (ha : ∀ k, 1/3 ≤ p k + p (k+1) ∧ p k + p (k+1) ≤ 1/2)
    (s : Fin 5 → ℝ) :
    (∑ j, bridgeCharge s (a j)) ≤ (Fintype.card J : ℝ) * (2/3 * ∑ k, s k) := by
  have hj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn (k) : 0 ≤ p k := nonneg_of_mul_nonneg_right (by rw [← hf]; positivity) hj
  have hsum (w : Fin 5 → ℝ) :
      (∑ j, w (a j)) = Fintype.card J * ∑ k, p k * w k := by
    rw [← sum_fiberwise univ a (fun j => w (a j)), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl (g := fun _ => w k) (fun j h => congrArg w (mem_filter.mp h).2)]
    rw [sum_const,nsmul_eq_mul,hf,mul_assoc]
  have ht : ∑ k, p k = 1 := by
    apply mul_left_cancel₀ hj.ne'
    rw [mul_one]
    simpa using (hsum (fun _ => 1)).symm
  rw [hsum]
  exact mul_le_mul_of_nonneg_left ((bridge_bound_iff p hn ht).mpr ⟨hc,ha⟩ s) hj.le

variable [Fintype E] [DecidableEq E] [Fintype I] [Nonempty I] [DecidableEq I]

/-- Use each specified matching the same number of times.
Each side has mean multiplicity two thirds across the list. -/
theorem pentagon_schedule (p : (E × Bool) ≃ (I × Fin 5))
    (hs : Simple (fun z => (p z).1)) (ha : After (fun z => (p z).1) ∅)
    (M : J → Finset E) (a : J → I → Fin 5)
    (hm : ∀ j i k, (p.symm (i,k)).1 ∈ M j ↔ k = a j i)
    (u : E → ℝ)
    (hf : ∀ e, ((univ.filter fun j => e ∈ M j).card : ℝ) = Fintype.card J * u e)
    (hcap : ∀ e, u e ≤ 1/3)
    (hadj : ∀ i k, let v := fun l => u (p.symm (i,l)).1
      1/3 ≤ v k + v (k+1) ∧ v k + v (k+1) ≤ 1/2) :
    ∃ t : ℕ, 0 < t ∧
      ∃ (d : Fin (3*t) → J → I → Bool) (F : Fin (3*t) → J → Finset (I × Fin 5)),
        (∀ b j, Connected (tags (rotate p (a j))) (sides (d b j) ∪ F b j)) ∧
        ∀ z, (∑ b, ∑ j, sideCopies (rotate p (a j)) (d b j) (F b j) z) =
          2*t*Fintype.card J := by
  apply side_schedule (fun j => rotate p (a j))
  intro w
  let s := fun i k => w (p.symm (i,k))
  have h (j) := (rotate_marked p (a j) (hm j)).bridges hs ha (fun z => w (rotate p (a j) z))
  choose d F hconn hcost using h
  refine ⟨d,F,hconn,(sum_le_sum (fun j _ => hcost j)).trans ?_⟩
  have he (j i) : bridgeCharge (fun k => w (rotate p (a j) (i,k))) 0 =
      bridgeCharge (s i) (a j i) := by
    simp [s, rotate, bridgeCharge, price, fee]
  have ht : (∑ z, w z) = ∑ i, ∑ k, s i k := by
    rw [← Fintype.sum_prod_type' s]
    exact (Equiv.sum_comp p.symm w).symm
  simp_rw [he]
  rw [sum_comm, ht, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => bridge_mean (fun j => a j i) (fun k => u (p.symm (i,k)).1)
    (fun k => ?_) (fun k => hcap _) (hadj i) (s i)
  rw [← hf]
  congr 2
  ext j
  simp [hm, eq_comm]

#print axioms bridge_mean
#print axioms pentagon_schedule

end CircuitSwitch
