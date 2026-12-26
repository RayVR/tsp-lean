import CutPacking
import SubtourConnection
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The number of cuts of bounded weight

A connected set of low total cost records each cut by its boundary.
The price of an edge is the number of cuts that cross it.
A binomial weight pays for cuts with fewer crossings than the bound.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives
variable {V : Type} [DecidableEq V] {r : V}

private def boundary (T : Finset (V × V)) (A : Side r) :=
  T.filter fun e => decide (e.1 ∈ A.val) ≠ decide (e.2 ∈ A.val)

private theorem boundary_inj {T : Finset (V × V)} (hT : Connected id T) :
    Function.Injective (boundary (r := r) T) := by
  intro A B he
  let f (v : V) := decide (v ∈ A.val) == decide (v ∈ B.val)
  have hc (e : V × V) (heT : e ∈ T) : f e.1 = f e.2 := by
    have hb : e ∈ boundary T A ↔ e ∈ boundary T B := by rw [he]
    simp only [boundary,mem_filter,heT,true_and] at hb
    unfold f
    revert hb
    generalize decide (e.1 ∈ A.val) = a
    generalize decide (e.2 ∈ A.val) = b
    generalize decide (e.1 ∈ B.val) = c
    generalize decide (e.2 ∈ B.val) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  apply Subtype.ext
  ext v
  have hi := hT f hc v r
  simpa [f,A.property.2,B.property.2] using hi

private theorem boundary_pos {T : Finset (V × V)} (hT : Connected id T) (A : Side r) :
    0 < (boundary T A).card := by
  obtain ⟨v,hv⟩ := A.property.1
  by_contra! hz
  have h := hT (fun i => decide (i ∈ A.val)) (fun e he => by
    by_contra hn
    exact (not_lt.mpr hz) (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩)) v r
  simp [hv,A.property.2] at h

private theorem charge (k j : ℕ) (hj : 0 < j) : k+1 ≤ j + k.choose j := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => omega
    | succ i =>
      by_cases hi : i ≤ k
      · rw [Nat.choose_succ_succ]
        have h := Nat.choose_pos hi
        simp only [Nat.succ_eq_add_one] at *
        omega
      · omega

private theorem charge_sum {T : Finset (V × V)} (hT : Connected id T)
    (F : Finset (Side r)) (k : ℕ) :
    (∑ A ∈ F, k.choose (boundary T A).card) < (T.card+1)^k := by
  let j (A : Side r) := (boundary T A).card
  have ht (i : ℕ) : (F.filter fun A => j A = i).card ≤ T.card^i := by
    apply le_trans _ (Nat.choose_le_pow _ _)
    rw [← card_powersetCard]
    exact card_le_card_of_injOn (boundary T) (fun A hA =>
      mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp hA).2⟩) (boundary_inj hT).injOn
  have hs (A : Side r) :
      k.choose (j A) = ∑ i ∈ range (k+1), if j A = i then k.choose i else 0 := by
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i h
      rw [mem_range] at h
      exact Nat.choose_eq_zero_of_lt (by omega)
  change (∑ A ∈ F, k.choose (j A)) < _
  simp_rw [hs]
  rw [sum_comm,add_pow]
  simp only [one_pow,mul_one,Nat.cast_id,← sum_filter,sum_const,smul_eq_mul]
  apply sum_lt_sum (fun i _ => Nat.mul_le_mul_right _ (ht i))
  refine ⟨0,by simp,?_⟩
  have he : (F.filter fun A => j A = 0) = ∅ := by
    ext A
    simp [j,(card_pos.mp (boundary_pos hT A)).ne_empty]
  simp [he]

variable [Fintype V] {x : V → V → ℝ}

/-- Count a cut once, on the side that excludes the root.
This is the tree count for cuts of weight at most k under a subtour point. -/
theorem light_cut_count (hx : SubtourFeasible x) (F : Finset (Side r)) (k : ℕ)
    (hk : ∀ A ∈ F, cutWeight x A.val ≤ k) : F.card < Fintype.card V ^ k := by
  haveI : Nonempty V := ⟨r⟩
  let c (u v : V) := ∑ A ∈ F, delta A.val u v
  have hn (u v : V) : 0 ≤ c u v := sum_nonneg fun A _ => delta_nonneg _ _ _
  obtain ⟨U,hU,hc⟩ := subtour_connection hx c hn
  obtain ⟨T,hsub,hT,f,_,ht⟩ := cutFee_small_completion (ends := id) ∅ U (by simpa)
  rw [sdiff_empty] at hsub
  rw [empty_union] at hT
  have ht' : T.card + 1 ≤ Fintype.card V := ht.trans (card_le_univ _)
  have hcost : (∑ e ∈ T, c e.1 e.2) ≤ objective c x := by
    have ho : 0 ≤ objective c x := mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (hx.nonneg i j))
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hn e.1 e.2)).trans
      (hc.trans (mul_le_of_le_one_left ho (sub_le_self _ (by positivity))))
  have hb : (∑ A ∈ F, (boundary T A).card) ≤ F.card * k := by
    have hb' : (∑ A ∈ F, ((boundary T A).card : ℝ)) ≤ ∑ _A ∈ F, (k : ℝ) := by
      unfold c at hcost
      rw [sum_comm,objective_sum x F (fun A => delta A.val)] at hcost
      simp only [delta,sum_boole] at hcost
      refine hcost.trans (sum_le_sum fun A hA => ?_)
      exact (objective_delta hx.symm _).le.trans (hk A hA)
    rw [sum_const,nsmul_eq_mul] at hb'
    exact_mod_cast hb'
  have h := sum_le_sum (s := F) (fun A _ => charge k _ (boundary_pos hT A))
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_add,Nat.mul_one] at h
  have hl := (charge_sum hT F k).trans_le (Nat.pow_le_pow_left ht' k)
  omega

#print axioms light_cut_count

end
end RailBridge.Transport
