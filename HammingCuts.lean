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
variable {V I : Type} [DecidableEq V] {r : V}

private def readCut (A : Side r) (i : I) (b : Bool) : (Option I × V → 𝔽) →+ 𝔽 where
  toFun y := ∑ v ∈ A.val, (y (some i,v) + if b then y (none,v) else 0)
  map_zero' := by simp
  map_add' := by
    intro a c
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases b <;> simp
    abel

private theorem read_block (A : Side r) (i : I) (b : Bool) (v : V) (t : I → 𝔽) :
    readCut A i b (block I v t) =
      if v ∈ A.val then t i + (if b then 1 else 0) else 0 := by
  change (∑ u ∈ A.val, ((if u = v then t i else 0) +
    if b then (if u = v then (1 : 𝔽) else 0) else 0)) = _
  cases b <;> simp [sum_add_distrib,ite_add_ite]

private theorem read_pair (A : Side r) (k : I) (i j : V) (t : I → 𝔽) :
    bit (readCut A k true (block I i t + block I j t)) +
    bit (readCut A k false (block I i t + block I j t)) = delta A.val i j := by
  simp only [map_add,read_block,delta]
  generalize t k = a
  by_cases hi : i ∈ A.val <;> by_cases hj : j ∈ A.val <;> fin_cases a <;>
    simp [hi,hj,bit,CharTwo.add_self_eq_zero]

variable [Fintype V] {c : V → V → ℝ} {B : ℝ}

private theorem read_target (A : Side r) (i : I) (b : Bool) (d : V → I → 𝔽) :
    readCut A i b (∑ v, (block I v).linear (d v)) = (∑ v ∈ A.val, d v) i := by
  let y := ∑ v, (block I v).linear (d v)
  have he (j : Option I) (v : V) : y (j,v) = j.elim 0 (d v) := by
    unfold y
    rw [sum_apply]
    change (∑ u, if v = u then j.elim 0 (d u) else 0) = _
    simp
  change (∑ v ∈ A.val, (y (some i,v) + if b then y (none,v) else 0)) = _
  simp only [he,Option.elim_some,Option.elim_none,ite_self,add_zero,sum_apply]

/-- Keep exactly the prices of those cuts whose label sum is nonzero. -/
theorem project_packing [Fintype I] (d : V → I → 𝔽) {p : Side r → ℝ}
    (hp : ∀ S, 0 ≤ p S)
    (hc : ∀ i j, (∑ S, p S * delta S.val i j) ≤ c i j) :
    ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Hamming L ∧
      Short c L (block I) ∧
      L (∑ v, (block I v).linear (d v)) =
        2 * ∑ S ∈ univ.filter (fun S : Side r => (∑ v ∈ S.val, d v) ≠ 0), p S := by
  let F := univ.filter (fun S : Side r => (∑ v ∈ S.val, d v) ≠ 0)
  have ha (A : ↥F) : ∃ i : I, (∑ v ∈ A.val.val, d v) i ≠ 0 :=
    Function.ne_iff.mp (mem_filter.mp A.property).2
  choose k hk using ha
  let q (e : ↥F × Bool) := readCut e.1.val (k e.1) e.2
  obtain ⟨L,hl,he⟩ := hamming_exists (w := fun e => p e.1.val) q (fun e => hp e.1.val)
  refine ⟨L,hl,?_,?_⟩
  · intro i j t
    rw [he,Fintype.sum_prod_type]
    simp only [q,Fintype.sum_bool,← mul_add,read_pair]
    rw [sum_coe_sort F (fun S => p S * delta S.val i j)]
    exact (sum_le_univ_sum_of_nonneg fun S => mul_nonneg (hp S) (delta_nonneg _ _ _)).trans
      (hc i j)
  rw [he,Fintype.sum_prod_type]
  simp only [q,Fintype.sum_bool,read_target,bit,hk,if_false,mul_one,← two_mul,← mul_sum,
    sum_coe_sort F p]
  rfl

/-- A demand that detects every paid cut retains the full value. -/
theorem of_packing [Fintype I] {d : V → I → 𝔽} {p : Side r → ℝ}
    (hp : ∀ S, 0 ≤ p S) (hB : 2 * ∑ S, p S = B)
    (hc : ∀ i j, (∑ S, p S * delta S.val i j) ≤ c i j)
    (hd : ∀ S, 0 < p S → (∑ v ∈ S.val, d v) ≠ 0) :
    ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Hamming L ∧
      Short c L (block I) ∧ L (∑ v, (block I v).linear (d v)) = B := by
  obtain ⟨L,hL,hs,he⟩ := project_packing d hp hc
  refine ⟨L,hL,hs,he.trans (Eq.trans ?_ hB)⟩
  congr 1
  apply sum_subset (filter_subset _ _)
  intro A hu h
  exact le_antisymm (not_lt.mp (fun hA => h (mem_filter.mpr ⟨hu,hd A hA⟩))) (hp A)

#print axioms project_packing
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
  have hd (S : Side r) (_ : 0 < p S) : (∑ v ∈ S.val, demand r v) ≠ 0 := by
    obtain ⟨v,hv⟩ := S.property.1
    intro hz'
    have h := congrFun hz' v
    simp [sum_apply,demand,sum_add_distrib,hv,S.property.2] at h
  obtain ⟨L,hL,hshort,hval⟩ := of_packing hp he hc hd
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
