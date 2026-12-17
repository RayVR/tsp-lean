import DirectedWalk
import DirectedSystems

/-!
The fractional cost and the mass of the other cross arcs give a bound on the scaled tour cost.
-/

namespace DirectedGap

open Finset TSPRealTours

noncomputable section

private theorem ATbal.cut_balance {W : Type} [Fintype W]
    {q : ℝ} {x : W → W → ℝ} (hx : ATbal q x) (f : W → Bool) :
    (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) =
      ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
  let I : W → ℝ := fun u ↦ if f u = true then 1 else 0
  have hzero : (∑ u, I u * ((∑ v, x u v) - ∑ v, x v u)) = 0 := by
    apply sum_eq_zero
    intro u _
    rw [hx.balance u, sub_self, mul_zero]
  have hweighted :
      (∑ u, I u * ((∑ v, x u v) - ∑ v, x v u)) =
        ∑ u, ∑ v, (I u - I v) * x u v := by
    simp_rw [mul_sub, mul_sum]
    rw [sum_sub_distrib]
    rw [sum_comm (f := fun u v ↦ I u * x v u)]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [← sub_eq_zero]
  calc
    _ = ∑ u, ∑ v, (I u - I v) * x u v := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      cases hu : f u <;> cases hv : f v <;> simp [I, hu, hv]
    _ = ∑ u, I u * ((∑ v, x u v) - ∑ v, x v u) := hweighted.symm
    _ = 0 := hzero

private theorem cut_decompose {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    (p : W → V) (q : ℝ) (x : W → W → ℝ)
    (T S : Finset (W × W)) (hT : T = univ.filter (fun e ↦ p e.1 ≠ p e.2))
    (hST : S ⊆ T) (hS : ∀ e ∈ S, x e.1 e.2 = q)
    (f : V → Bool) (b : Bool) :
    (∑ u, ∑ v, if f (p u) = b ∧ f (p v) = !b then x u v else 0) =
      q * (∑ e : ↥S, if f (p e.1.1) = b ∧ f (p e.1.2) = !b then (1 : ℝ) else 0) +
        ∑ e ∈ T \ S, if f (p e.1) = b ∧ f (p e.2) = !b then x e.1 e.2 else 0 := by
  let F : W × W → ℝ := fun e ↦
    if f (p e.1) = b ∧ f (p e.2) = !b then x e.1 e.2 else 0
  have hzero (e : W × W) (he : e ∉ T) : F e = 0 := by
    have heq : p e.1 = p e.2 := by
      rw [hT] at he
      simp only [mem_filter, mem_univ, true_and, not_ne_iff] at he
      exact he
    simp [F, heq]
  have hall : (∑ e : W × W, F e) = ∑ e ∈ T, F e := by
    symm
    apply sum_subset (subset_univ T)
    intro e _ he
    exact hzero e he
  have hselected : (∑ e ∈ S, F e) =
      q * ∑ e : ↥S, if f (p e.1.1) = b ∧ f (p e.1.2) = !b then (1 : ℝ) else 0 := by
    calc
      (∑ e ∈ S, F e) =
          ∑ e ∈ S, q * (if f (p e.1) = b ∧ f (p e.2) = !b then 1 else 0) := by
            apply sum_congr rfl
            intro e he
            dsimp only [F]
            rw [hS e he]
            split <;> simp_all
      _ = q * ∑ e ∈ S, (if f (p e.1) = b ∧ f (p e.2) = !b then 1 else 0) := by
            rw [Finset.mul_sum]
      _ = _ := by
            rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)]
  calc
    (∑ u, ∑ v, if f (p u) = b ∧ f (p v) = !b then x u v else 0) =
        ∑ e : W × W, F e := by
          rw [Fintype.sum_prod_type]
    _ = ∑ e ∈ T, F e := hall
    _ = (∑ e ∈ S, F e) + ∑ e ∈ T \ S, F e := by
          rw [← sum_sdiff hST]
          ring
    _ = _ := by
          rw [hselected]

/-- The mass of the other cross arcs gives a bound on the cost deficit. -/
theorem projection_charge {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nontrivial V]
    (p : W → V) (_hp : Function.Surjective p)
    (c : V → V → ℝ) (hdiag : ∀ u, c u u = 0)
    (hoffdiag : ∀ u v, u ≠ v → 1 ≤ c u v)
    (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (C : ℝ) (hC : 0 ≤ C)
    (htour : ∀ a l, IsTour a l → C ≤ pathCost c a l a)
    (q : ℝ) (x : W → W → ℝ) (hx : ATbal q x)
    (S : Finset (W × W))
    (hSsub : S ⊆ (univ : Finset (W × W)).filter (fun e ↦ p e.1 ≠ p e.2))
    (hS : ∀ e ∈ S, x e.1 e.2 = q) :
    C * q ≤ (∑ e : W × W, c (p e.1) (p e.2) * x e.1 e.2) +
      C * (∑ e ∈ (univ : Finset (W × W)).filter (fun e ↦ p e.1 ≠ p e.2) \ S,
        x e.1 e.2) := by
  classical
  let T : Finset (W × W) := univ.filter (fun e ↦ p e.1 ≠ p e.2)
  let rem : ℝ := ∑ e ∈ T \ S, x e.1 e.2
  let cost : ℝ := ∑ e : W × W, c (p e.1) (p e.2) * x e.1 e.2
  have hc_nonneg (u v : V) : 0 ≤ c u v := by
    by_cases huv : u = v
    · subst v
      rw [hdiag]
    · exact le_trans zero_le_one (hoffdiag u v huv)
  have hcost : 0 ≤ cost := by
    apply sum_nonneg
    intro e _
    exact mul_nonneg (hc_nonneg _ _) (hx.box _ _).1
  have hrem : 0 ≤ rem := by
    apply sum_nonneg
    intro e he
    exact (hx.box e.1 e.2).1
  change C * q ≤ cost + C * rem
  by_cases hlarge : q ≤ rem
  · nlinarith [mul_le_mul_of_nonneg_left hlarge hC]
  have hsmall : rem < q := lt_of_not_ge hlarge
  have hq : 0 < q := lt_of_le_of_lt hrem hsmall
  let outCount (f : V → Bool) (b : Bool) : ℕ :=
    ∑ e : ↥S, if f (p e.1.1) = b ∧ f (p e.1.2) = !b then 1 else 0
  let remainder (f : V → Bool) (b : Bool) : ℝ :=
    ∑ e ∈ T \ S, if f (p e.1) = b ∧ f (p e.2) = !b then x e.1 e.2 else 0
  have hremainder_nonneg (f : V → Bool) (b : Bool) : 0 ≤ remainder f b := by
    apply sum_nonneg
    intro e he
    split
    · exact (hx.box e.1 e.2).1
    · exact le_rfl
  have hremainder_le (f : V → Bool) (b : Bool) : remainder f b ≤ rem := by
    apply sum_le_sum
    intro e he
    split
    · exact le_rfl
    · exact (hx.box e.1 e.2).1
  have hdecompose (f : V → Bool) (b : Bool) :
      (∑ u, ∑ v, if f (p u) = b ∧ f (p v) = !b then x u v else 0) =
        q * outCount f b + remainder f b := by
    have hd := cut_decompose p q x T S rfl hSsub hS f b
    simpa only [outCount, remainder, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] using hd
  have hcount_pos (f : V → Bool) (hf : ∃ u v, f u ≠ f v) (b : Bool) :
      1 ≤ outCount f b := by
    obtain ⟨a, z, haz⟩ := hf
    obtain ⟨u, rfl⟩ := _hp a
    obtain ⟨v, rfl⟩ := _hp z
    have hfp : ∃ u v : W, f (p u) ≠ f (p v) := ⟨u, v, haz⟩
    have hbound : q ≤ q * outCount f b + remainder f b := by
      cases b with
      | false =>
          have hcut := hx.inCut (fun w ↦ f (p w)) hfp
          simpa only [Bool.not_false] using (hcut.trans_eq (hdecompose f false))
      | true =>
          have hcut := hx.outCut (fun w ↦ f (p w)) hfp
          simpa only [Bool.not_true] using (hcut.trans_eq (hdecompose f true))
    have hn : outCount f b ≠ 0 := by
      intro hz
      rw [hz, Nat.cast_zero, mul_zero, zero_add] at hbound
      exact (not_le_of_gt hsmall) (hbound.trans (hremainder_le f b))
    omega
  have hcount_eq (f : V → Bool) : outCount f true = outCount f false := by
    have hbal := ATbal.cut_balance hx (fun u ↦ f (p u))
    have hout := hdecompose f true
    have hin := hdecompose f false
    simp only [Bool.not_true] at hout
    simp only [Bool.not_false] at hin
    rw [hout, hin] at hbal
    have hr₁ := hremainder_nonneg f true
    have hr₂ := hremainder_nonneg f false
    have hr₁' := (hremainder_le f true).trans_lt hsmall
    have hr₂' := (hremainder_le f false).trans_lt hsmall
    apply Nat.le_antisymm
    · by_contra hn
      have hab : outCount f false < outCount f true := Nat.lt_of_not_ge hn
      have hcast : (outCount f false : ℝ) + 1 ≤ outCount f true := by exact_mod_cast hab
      nlinarith
    · by_contra hn
      have hab : outCount f true < outCount f false := Nat.lt_of_not_ge hn
      have hcast : (outCount f true : ℝ) + 1 ≤ outCount f false := by exact_mod_cast hab
      nlinarith
  let g : ↥S → V × V := fun e ↦ (p e.1.1, p e.1.2)
  have hspan : Spanning g (fun _ ↦ 1) := by
    constructor
    · intro f
      unfold flux g
      have heq := hcount_eq f
      change (∑ e : ↥S, (1 : ℤ) *
        ((if f (p e.1.1) then 1 else 0) - (if f (p e.1.2) then 1 else 0))) = 0
      simp only [one_mul]
      calc
        _ = (outCount f true : ℤ) - outCount f false := by
          calc
            _ = ∑ e : ↥S,
                (((if f (p e.1.1) = true ∧ f (p e.1.2) = false then 1 else 0 : ℕ) : ℤ) -
                  ((if f (p e.1.1) = false ∧ f (p e.1.2) = true then 1 else 0 : ℕ) : ℤ)) := by
                    apply sum_congr rfl
                    intro e _
                    cases hu : f (p e.1.1) <;> cases hv : f (p e.1.2) <;> simp [hu, hv]
            _ = _ := by
              rw [sum_sub_distrib]
              norm_cast
        _ = 0 := by rw [heq, sub_self]
    · intro f hf
      unfold variation g
      have hout := hcount_pos f hf true
      have hin := hcount_pos f hf false
      calc
        2 ≤ outCount f true + outCount f false := by omega
        _ = ∑ e : ↥S, if f (p e.1.1) ≠ f (p e.1.2) then 1 else 0 := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          cases hu : f (p e.1.1) <;> cases hv : f (p e.1.2) <;>
            simp [outCount, hu, hv]
  have hSne : S.Nonempty := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    let f : V → Bool := fun z ↦ decide (z = u)
    have hf : ∃ a b, f a ≠ f b := by
      exact ⟨u, v, by simp [f, huv, Ne.symm huv]⟩
    have hpcount := hcount_pos f hf true
    by_cases hs : S.Nonempty
    · exact hs
    · have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hs
      subst S
      simp [outCount] at hpcount
  letI : Nonempty ↥S := Finset.nonempty_coe_sort.mpr hSne
  obtain ⟨a, l, htour', hpath⟩ := spanning_tour c hdiag hc_nonneg htriangle g hspan
  have hselected : C ≤ ∑ e : ↥S, c (g e).1 (g e).2 :=
    (htour a l htour').trans hpath
  have hselected_cost : q * (∑ e : ↥S, c (g e).1 (g e).2) ≤ cost := by
    calc
      q * (∑ e : ↥S, c (g e).1 (g e).2) =
          ∑ e ∈ S, c (p e.1) (p e.2) * x e.1 e.2 := by
            simp only [g]
            rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl)
              (fun e ↦ c (p e.1) (p e.2))]
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro e he
            rw [hS e he]
            ring
      _ ≤ ∑ e : W × W, c (p e.1) (p e.2) * x e.1 e.2 := by
        exact sum_le_univ_sum_of_nonneg fun e ↦
          mul_nonneg (hc_nonneg _ _) (hx.box _ _).1
      _ = cost := rfl
  nlinarith [mul_le_mul_of_nonneg_left hselected (le_of_lt hq)]

#print axioms projection_charge

end

end DirectedGap
