import AffineTours
import CutObjectives
import SupportClosure

/-!
# Weighted Hamming lengths and the subtour bound

For an active coordinate, some pair of cities has different linear parts.
Translation by one binary vector exchanges equality and inequality for this
pair. At least half of the inputs then give a nonconstant cut.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives

variable {I J K V : Type}

/-- The ordinary Hamming weight of a bit. -/
def bit (a : 𝔽) : ℝ := if a = 0 then 0 else 1

theorem bit_nonneg (a : 𝔽) : 0 ≤ bit a := ite_nonneg le_rfl zero_le_one

theorem bit_add (a b : 𝔽) : bit (a + b) ≤ bit a + bit b := by
  fin_cases a <;> fin_cases b <;> simp [bit,CharTwo.add_self_eq_zero]

/-- A nonnegative sum of binary linear tests. -/
def Hamming (L : AddGroupSeminorm (J → 𝔽)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (q : K → (J → 𝔽) →+ 𝔽),
    (∀ k, 0 ≤ w k) ∧ ∀ z, L z = ∑ k, w k * bit (q k z)

theorem hamming_exists [Fintype K] {w : K → ℝ}
    (q : K → (J → 𝔽) →+ 𝔽) (hw : ∀ k, 0 ≤ w k) :
    ∃ L : AddGroupSeminorm (J → 𝔽), Hamming L ∧
      ∀ z, L z = ∑ k, w k * bit (q k z) := by
  let a (z) := ∑ k, w k * bit (q k z)
  have ht (x y) : a (x + y) ≤ a x + a y := by
    unfold a
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [map_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (bit_add _ _) (hw k)
  have hz : a 0 = 0 := by simp [a,bit]
  have hn (x) : a (-x) = a x := congrArg a (neg_eq_of_add_eq_zero_right (twice x))
  exact ⟨⟨a,hz,ht,hn⟩,⟨K,inferInstance,w,q,hw,fun _ => rfl⟩,fun _ => rfl⟩

variable [Fintype V] [DecidableEq V] {x c : V → V → ℝ}

private theorem cut_lower (hx : SubtourFeasible x) (f : V → 𝔽)
    {u v : V} (hne : f u ≠ f v) :
    2 ≤ objective (fun i j => bit (f i + f j)) x := by
  let S := univ.filter fun i => f i ≠ 0
  have he (i j) : bit (f i + f j) = delta S i j := by
    simp only [S,delta,mem_filter,mem_univ,true_and]
    generalize f i = a
    generalize f j = b
    fin_cases a <;> fin_cases b <;> simp [bit,CharTwo.add_self_eq_zero]
  simp_rw [he]
  rw [objective_delta hx.symm]
  apply hx.subtour
  · by_cases hu : f u = 0
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,fun hv => hne (hu.trans hv.symm)⟩⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  intro ht
  have ho (i) : f i = 1 := by
    have hm : i ∈ S := ht.symm ▸ mem_univ i
    have hh := (mem_filter.mp hm).2
    exact (show ∀ b : 𝔽, b ≠ 0 → b = 1 by decide) _ hh
  exact hne ((ho u).trans (ho v).symm)

private theorem nonneg (hx : SubtourFeasible x) (f : V → 𝔽) :
    0 ≤ objective (fun i j => bit (f i + f j)) x := by
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (bit_nonneg _) (hx.nonneg i j))

#print axioms hamming_exists

variable [Fintype I] [DecidableEq I]
    {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)} {d : V → I → 𝔽}

private theorem coordinate (r : V) (hx : SubtourFeasible x) (hd : ∑ v, d v = 0)
    (q : (J → 𝔽) →+ 𝔽) :
    (∑ _ : I → 𝔽, bit (q (∑ v, (X v).linear (d v)))) ≤
      ∑ t : I → 𝔽, objective (fun i j => bit (q (X i t) + q (X j t))) x := by
  let f (t : I → 𝔽) (v : V) := q (X v t)
  let a (t) := objective (fun i j => bit (f t i + f t j)) x
  by_cases hz : q (∑ v, (X v).linear (d v)) = 0
  · simp only [bit,hz,if_true,sum_const_zero]
    exact sum_nonneg fun t _ => nonneg hx (f t)
  have he : ∃ v, q ((X v).linear (d v)) ≠ q ((X r).linear (d v)) := by
    by_contra! h
    apply hz
    rw [map_sum]
    simp_rw [h]
    rw [← map_sum,← map_sum,hd,map_zero,map_zero]
  obtain ⟨v,hv⟩ := he
  have hp (t : I → 𝔽) : 2 ≤ a t + a (d v + t) := by
    by_cases ht : f t v = f t r
    · have hn : f (d v + t) v ≠ f (d v + t) r := by
        unfold f at ht ⊢
        rwa [shift,shift,map_add,map_add,ht,ne_eq,add_left_inj]
      exact le_add_of_nonneg_of_le (nonneg hx (f t)) (cut_lower hx _ hn)
    exact le_add_of_le_of_nonneg (cut_lower hx _ ht) (nonneg hx (f (d v + t)))
  have ha := sum_le_sum (s := univ) fun t _ => hp t
  have hs : (∑ t, a (d v + t)) = ∑ t, a t := Equiv.sum_comp (Equiv.addLeft (d v)) a
  rw [sum_add_distrib,hs,sum_const,nsmul_eq_mul] at ha
  change (∑ _ : I → 𝔽, bit (q (∑ v, (X v).linear (d v)))) ≤ ∑ t, a t
  rw [sum_const,nsmul_eq_mul,bit,if_neg hz]
  linarith only [ha]

/-- Every affine test with a weighted Hamming length is valid at factor one. -/
theorem Hamming.bound {L : AddGroupSeminorm (J → 𝔽)} (h : Hamming L)
    (r : V) (hs : Short c L X) (hd : ∑ v, d v = 0) (hx : SubtourFeasible x) :
    L (∑ v, (X v).linear (d v)) ≤ objective c x := by
  obtain ⟨K,hK,w,q,hw,hL⟩ := h
  let C (k : K) (t : I → 𝔽) (i j : V) := bit (q k (X i t) + q k (X j t))
  have ht (t) : (∑ k, w k * objective (C k t) x) ≤ objective c x := by
    simp_rw [← objective_mul]
    rw [← objective_sum]
    apply HalfCuts.objective_mono hx
    intro u v
    simpa only [hL,map_add,C] using hs u v t
  let y := ∑ v, (X v).linear (d v)
  have hsum : (∑ _ : I → 𝔽, L y) ≤ ∑ _ : I → 𝔽, objective c x := by
    apply le_trans _ (sum_le_sum fun t _ => ht t)
    simp_rw [hL]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (coordinate (X := X) r hx hd (q k)) (hw k)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left hsum (by simp)

#print axioms Hamming.bound

end
end RailBridge.Transport
