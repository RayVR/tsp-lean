import HammingLength
import TourTensor
import CutPacking
import SubtourVertex

/-!
# Two binary coordinates for each cut

Each cut price pays for two bits. Exactly one bit changes on a step
across the cut. Both bits are active on the target matrix.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open CutObjectives FractionalCuts
variable {V : Type} [DecidableEq V] {r : V}

private def readCut (A : Side r) (b : Bool) : (Option V × V → 𝔽) →+ 𝔽 where
  toFun y := ∑ v ∈ A.val, (y (some A.property.1.choose,v) + if b then y (none,v) else 0)
  map_zero' := by simp
  map_add' := by
    intro a c
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases b <;> simp
    abel

private theorem read_block (A : Side r) (b : Bool) (v : V) (t : V → 𝔽) :
    readCut A b (block V v t) =
      if v ∈ A.val then t A.property.1.choose + (if b then 1 else 0) else 0 := by
  change (∑ u ∈ A.val, ((if u = v then t A.property.1.choose else 0) +
    if b then (if u = v then (1 : 𝔽) else 0) else 0)) = _
  cases b <;> simp [sum_add_distrib,ite_add_ite]

private theorem read_pair (A : Side r) (i j : V) (t : V → 𝔽) :
    bit (readCut A true (block V i t + block V j t)) +
    bit (readCut A false (block V i t + block V j t)) = delta A.val i j := by
  simp only [map_add,read_block,delta]
  generalize t A.property.1.choose = k
  by_cases hi : i ∈ A.val <;> by_cases hj : j ∈ A.val <;> fin_cases k <;>
    simp [hi,hj,bit,CharTwo.add_self_eq_zero]

variable [Fintype V] {c : V → V → ℝ} {B : ℝ}

private theorem read_target (A : Side r) (b : Bool) :
    readCut A b (target r) = 1 := by
  change (∑ v ∈ A.val, (target r (some A.property.1.choose,v) +
    if b then target r (none,v) else 0)) = 1
  simp [target_value,demand,sum_add_distrib,A.property.1.choose_spec,A.property.2]

/-- A feasible cut packing gives a Hamming length on the same space as the tour length. -/
theorem of_packing {p : Side r → ℝ} (hp : ∀ S, 0 ≤ p S)
    (hB : 2 * ∑ S, p S = B)
    (hc : ∀ i j, (∑ S, p S * delta S.val i j) ≤ c i j) :
    ∃ L : AddGroupSeminorm (Option V × V → 𝔽), Hamming L ∧
      Short c L (block V) ∧ L (target r) = B := by
  let q (e : Side r × Bool) := readCut e.1 e.2
  obtain ⟨L,hl,he⟩ := hamming_exists (w := fun e => p e.1) q (fun e => hp e.1)
  refine ⟨L,hl,?_,?_⟩
  · intro i j t
    rw [he,Fintype.sum_prod_type]
    simp only [q,Fintype.sum_bool,← mul_add,read_pair]
    exact hc i j
  rw [he,Fintype.sum_prod_type]
  simp only [q,Fintype.sum_bool,read_target,bit,one_ne_zero,if_false,mul_one,← two_mul,← mul_sum]
  exact hB

#print axioms of_packing

variable [Nontrivial V]

/-- The maximum Hamming length of the target equals the minimum subtour value. -/
theorem exact_hamming (r : V) (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ (L : AddGroupSeminorm (Option V × V → 𝔽)) (x : V → V → ℝ),
      Hamming L ∧ Short c L (block V) ∧ SubtourFeasible x ∧
      L (target r) = objective c x := by
  obtain ⟨_,_,_,hl,_⟩ := exact_length r hs hz hn ht
  obtain ⟨y,hy,_⟩ := tour_point hl
  obtain ⟨x,hx,hmin⟩ := isCompact_subtourFeasible.exists_isMinOn
    ⟨y,hy⟩ (show Continuous (objective c) by unfold objective; fun_prop).continuousOn
  change SubtourFeasible x at hx
  have hB : 0 ≤ objective c x := mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (hx.nonneg i j))
  obtain ⟨p,hp,he,hc⟩ := cut_packing r hs hz hn ht hB (fun _ h => hmin h)
  obtain ⟨L,hL,hshort,hval⟩ := of_packing hp he hc
  exact ⟨L,x,hL,hshort,hx,hval⟩

/-- The same block constraint gives the two optima. Only the class of lengths changes. -/
theorem subtour_iff_hamming (r : V) (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) (B : ℝ) :
    (∀ x, SubtourFeasible x → B ≤ objective c x) ↔
    ∃ L : AddGroupSeminorm (Option V × V → 𝔽),
      Hamming L ∧ Short c L (block V) ∧ B ≤ L (target r) := by
  constructor
  · intro h
    obtain ⟨L,x,hL,hs,hx,he⟩ := exact_hamming r hs hz hn ht
    exact ⟨L,hL,hs,(h x hx).trans_eq he.symm⟩
  rintro ⟨L,hL,hs,he⟩ x hx
  exact he.trans (hL.bound r hs (demand_zero r) hx)

#print axioms exact_hamming
#print axioms subtour_iff_hamming

end
end RailBridge.Transport
