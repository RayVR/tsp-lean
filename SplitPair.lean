import SplitMaximum

/-!
# Tight shores and positive row residuals

If each pair of positive row residuals belongs to a tight shore, then each
row has sum two. The proof uses a maximal tight shore and cut posimodularity.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem deficit_eq_cut_add_residual (z : W → W → ℝ) (A : Finset W) :
    2 * (A.card : ℝ) - crossWeight z A A =
      cutWeight z A + ∑ i ∈ A, (2 - ∑ j, z i j) := by
  unfold cutWeight crossWeight
  simp_rw [← sum_add_sum_compl A]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sum_add_distrib]
  ring

private theorem residual_union_inter (z : W → W → ℝ) (A B : Finset W) :
    (∑ i ∈ A, (2 - ∑ j, z i j)) + ∑ i ∈ B, (2 - ∑ j, z i j) =
      (∑ i ∈ A ∪ B, (2 - ∑ j, z i j)) +
        ∑ i ∈ A ∩ B, (2 - ∑ j, z i j) := by
  rw [sum_union_inter]

private theorem cut_submodularity (z : W → W → ℝ)
    (hs : ∀ i j, z i j = z j i) (A B : Finset W) :
    cutWeight z A + cutWeight z B =
      cutWeight z (A ∩ B) + cutWeight z (A ∪ B) +
        2 * crossWeight z (A \ B) (B \ A) := by
  have h := posimodularity hs A Bᶜ
  have hAB : A \ Bᶜ = A ∩ B := by ext; simp
  have hBA : Bᶜ \ A = (A ∪ B)ᶜ := by ext; simp [and_comm]
  have hI : A ∩ Bᶜ = A \ B := by ext; simp
  have hU : (A ∪ Bᶜ)ᶜ = B \ A := by ext; simp [and_comm]
  rw [cutWeight_compl hs B, hAB, hBA, cutWeight_compl hs (A ∪ B), hI, hU] at h
  exact h

private theorem deficit_submodularity (z : W → W → ℝ)
    (hs : ∀ i j, z i j = z j i) (hn : ∀ i j, 0 ≤ z i j)
    (A B : Finset W) :
    2 * ((A ∩ B).card : ℝ) - crossWeight z (A ∩ B) (A ∩ B) +
        (2 * ((A ∪ B).card : ℝ) - crossWeight z (A ∪ B) (A ∪ B)) ≤
      (2 * (A.card : ℝ) - crossWeight z A A) +
        (2 * (B.card : ℝ) - crossWeight z B B) := by
  have hc := cut_submodularity z hs A B
  have hr := residual_union_inter z A B
  have hcross : 0 ≤ crossWeight z (A \ B) (B \ A) := by
    unfold crossWeight
    exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hn i j
  rw [deficit_eq_cut_add_residual, deficit_eq_cut_add_residual,
    deficit_eq_cut_add_residual, deficit_eq_cut_add_residual]
  linarith

private theorem residual_posimodularity (z : W → W → ℝ)
    (A B : Finset W) :
    (∑ i ∈ A, (2 - ∑ j, z i j)) + ∑ i ∈ B, (2 - ∑ j, z i j) =
      (∑ i ∈ A \ B, (2 - ∑ j, z i j)) +
        ∑ i ∈ B \ A, (2 - ∑ j, z i j) +
          2 * ∑ i ∈ A ∩ B, (2 - ∑ j, z i j) := by
  let r : W → ℝ := fun i ↦ 2 - ∑ j, z i j
  have hAB : A ∪ B = (A \ B) ∪ B := by ext; simp
  have hdAB : Disjoint (A \ B) B := by
    apply disjoint_left.mpr
    intro x hx hB
    exact (mem_sdiff.mp hx).2 hB
  have hB : B = (B \ A) ∪ (A ∩ B) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdB : Disjoint (B \ A) (A ∩ B) := by
    apply disjoint_left.mpr
    intro x hx hI
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hI).1
  have hu := residual_union_inter z A B
  change (∑ i ∈ A, r i) + ∑ i ∈ B, r i = _
  change (∑ i ∈ A, r i) + ∑ i ∈ B, r i = _ at hu
  have hsumB : (∑ i ∈ B, r i) =
      (∑ i ∈ B \ A, r i) + ∑ i ∈ A ∩ B, r i := by
    calc
      (∑ i ∈ B, r i) = ∑ i ∈ (B \ A) ∪ (A ∩ B), r i := by rw [← hB]
      _ = _ := sum_union hdB
  have hsumU : (∑ i ∈ A ∪ B, r i) =
      (∑ i ∈ A \ B, r i) + ∑ i ∈ B \ A, r i +
        ∑ i ∈ A ∩ B, r i := by
    calc
      (∑ i ∈ A ∪ B, r i) = ∑ i ∈ (A \ B) ∪ B, r i := by rw [← hAB]
      _ = (∑ i ∈ A \ B, r i) + ∑ i ∈ B, r i := sum_union hdAB
      _ = _ := by rw [hsumB]; ring
  rw [hsumU] at hu
  linarith

private theorem deficit_posimodularity (z : W → W → ℝ)
    (hs : ∀ i j, z i j = z j i) (A B : Finset W) :
    (2 * (A.card : ℝ) - crossWeight z A A) +
        (2 * (B.card : ℝ) - crossWeight z B B) =
      (2 * ((A \ B).card : ℝ) - crossWeight z (A \ B) (A \ B)) +
        (2 * ((B \ A).card : ℝ) - crossWeight z (B \ A) (B \ A)) +
          2 * crossWeight z (A ∩ B) (A ∪ B)ᶜ +
          2 * ∑ i ∈ A ∩ B, (2 - ∑ j, z i j) := by
  have hc := posimodularity hs A B
  have hr := residual_posimodularity z A B
  rw [deficit_eq_cut_add_residual, deficit_eq_cut_add_residual,
    deficit_eq_cut_add_residual, deficit_eq_cut_add_residual]
  linarith

private theorem deficit_compl (z : W → W → ℝ)
    (hs : ∀ i j, z i j = z j i) (A : Finset W) :
    2 * (Aᶜ.card : ℝ) - crossWeight z Aᶜ Aᶜ =
      (2 * (A.card : ℝ) - crossWeight z A A) -
        (∑ i ∈ A, (2 - ∑ j, z i j)) +
          ∑ i ∈ Aᶜ, (2 - ∑ j, z i j) := by
  rw [deficit_eq_cut_add_residual, deficit_eq_cut_add_residual,
    cutWeight_compl hs]
  ring

/-- The tight shores imply equality in each row bound. -/
theorem rows_eq_two_of_pair_tight
    (hcard : 2 ≤ Fintype.card W) (z : W → W → ℝ)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hn : ∀ i j, 0 ≤ z i j) (hr : ∀ i, ∑ j, z i j ≤ 2)
    (hdef : ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ 2 * (A.card : ℝ) - crossWeight z A A)
    (hpair : ∀ i j, i ≠ j → 0 < 2 - ∑ k, z i k → 0 < 2 - ∑ k, z j k →
      ∃ A : Finset W, A.Nonempty ∧ A ≠ univ ∧
        2 * (A.card : ℝ) - crossWeight z A A = 2 ∧ i ∈ A ∧ j ∈ A) :
    ∀ i, ∑ j, z i j = 2 := by
  intro i
  apply le_antisymm (hr i)
  by_contra hlt
  have hri : 0 < 2 - ∑ j, z i j := by linarith
  let F : Finset (Finset W) := univ.filter fun A ↦
    A.Nonempty ∧ A ≠ univ ∧
      2 * (A.card : ℝ) - crossWeight z A A = 2 ∧ i ∈ A
  have hiProper : ({i} : Finset W) ≠ univ := by
    intro he
    have hc := congrArg card he
    simp at hc
    omega
  have hiF : ({i} : Finset W) ∈ F := by
    simp only [F, mem_filter, mem_univ, true_and]
    refine ⟨singleton_nonempty i, hiProper, ?_, mem_singleton_self i⟩
    simp [crossWeight, hd]
  have hF : F.Nonempty := ⟨{i}, hiF⟩
  obtain ⟨A, hAF, hAmax⟩ := exists_mem_eq_sup F hF card
  have hAdata := (mem_filter.mp hAF).2
  have hA : A.Nonempty := hAdata.1
  have hAproper : A ≠ univ := hAdata.2.1
  have hAtight : 2 * (A.card : ℝ) - crossWeight z A A = 2 := hAdata.2.2.1
  have hiA : i ∈ A := hAdata.2.2.2
  have hres_nonneg (v : W) : 0 ≤ 2 - ∑ j, z v j := by linarith [hr v]
  have houtside : ∀ j, j ∉ A → 2 - ∑ k, z j k = 0 := by
    intro j hjA
    apply le_antisymm ?_ (hres_nonneg j)
    by_contra hjpos
    have hrj : 0 < 2 - ∑ k, z j k := lt_of_not_ge hjpos
    have hij : i ≠ j := fun hij ↦ hjA (hij ▸ hiA)
    obtain ⟨B, hB, hBproper, hBtight, hiB, hjB⟩ := hpair i j hij hri hrj
    have hUnion : A ∪ B = univ := by
      by_contra hUproper
      have hI : (A ∩ B).Nonempty := ⟨i, mem_inter.mpr ⟨hiA, hiB⟩⟩
      have hIproper : A ∩ B ≠ univ := by
        intro he
        exact hAproper (eq_univ_of_forall fun v ↦ (mem_inter.mp (he.symm ▸ mem_univ v)).1)
      have hU : (A ∪ B).Nonempty := hA.mono (subset_union_left)
      have hdi := deficit_submodularity z hs hn A B
      have hIt := hdef (A ∩ B) hI hIproper
      have hUt := hdef (A ∪ B) hU hUproper
      have hUtight : 2 * ((A ∪ B).card : ℝ) -
          crossWeight z (A ∪ B) (A ∪ B) = 2 := by linarith
      have hUF : A ∪ B ∈ F := by
        apply mem_filter.mpr
        exact ⟨mem_univ _, hU, hUproper, hUtight, mem_union_left B hiA⟩
      have hle := le_sup (f := card) hUF
      rw [hAmax] at hle
      have hstrict : A.card < (A ∪ B).card := by
        apply card_lt_card
        refine ⟨subset_union_left, ?_⟩
        intro hsub
        exact hjA (hsub (mem_union_right A hjB))
      omega
    have hBA : (B \ A).Nonempty := ⟨j, mem_sdiff.mpr ⟨hjB, hjA⟩⟩
    have hAB : (A \ B).Nonempty := by
      obtain ⟨v, hvB⟩ : ∃ v, v ∉ B := by
        by_contra h
        push_neg at h
        exact hBproper (eq_univ_of_forall h)
      have hvU : v ∈ A ∪ B := hUnion.symm ▸ mem_univ v
      have hvA : v ∈ A := (mem_union.mp hvU).resolve_right hvB
      exact ⟨v, mem_sdiff.mpr ⟨hvA, hvB⟩⟩
    have hABproper : A \ B ≠ univ := by
      intro he
      obtain ⟨v, hv⟩ := hB
      have hv' : v ∈ A \ B := he.symm ▸ mem_univ v
      exact (mem_sdiff.mp hv').2 hv
    have hBAproper : B \ A ≠ univ := by
      intro he
      obtain ⟨v, hv⟩ := hA
      have hv' : v ∈ B \ A := he.symm ▸ mem_univ v
      exact (mem_sdiff.mp hv').2 hv
    have hD1 := hdef (A \ B) hAB hABproper
    have hD2 := hdef (B \ A) hBA hBAproper
    have hriInter : 2 - ∑ k, z i k ≤
        ∑ v ∈ A ∩ B, (2 - ∑ k, z v k) := by
      exact single_le_sum (fun v _ ↦ hres_nonneg v)
        (mem_inter.mpr ⟨hiA, hiB⟩)
    have hp := deficit_posimodularity z hs A B
    have hzeroCross : crossWeight z (A ∩ B) (A ∪ B)ᶜ = 0 := by
      rw [hUnion, compl_univ]
      simp [crossWeight]
    rw [hzeroCross, mul_zero, add_zero] at hp
    linarith
  have hresApos : 0 < ∑ v ∈ A, (2 - ∑ j, z v j) := by
    have hle := single_le_sum (fun v _ ↦ hres_nonneg v) hiA
    linarith
  have hresAc : ∑ v ∈ Aᶜ, (2 - ∑ j, z v j) = 0 := by
    apply sum_eq_zero
    intro v hv
    exact houtside v (mem_compl.mp hv)
  have hAc : Aᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    exact hAproper (by rw [← compl_compl A, he, compl_empty])
  have hAcProper : Aᶜ ≠ univ := by
    intro he
    have hAe : A = ∅ := by rw [← compl_compl A, he, compl_univ]
    exact hA.ne_empty hAe
  have hDc := hdef Aᶜ hAc hAcProper
  have hcomp := deficit_compl z hs A
  linarith

#print axioms rows_eq_two_of_pair_tight

/-- A subtour point dominates the initial table. -/
theorem exists_dominating_subtour
    (hcard : 2 ≤ Fintype.card W) (z₀ : W → W → ℝ)
    (hs₀ : ∀ i j, z₀ i j = z₀ j i) (hd₀ : ∀ i, z₀ i i = 0)
    (hn₀ : ∀ i j, 0 ≤ z₀ i j) (hr₀ : ∀ i, ∑ j, z₀ i j ≤ 2)
    (hdef₀ : ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ 2 * (A.card : ℝ) - crossWeight z₀ A A) :
    ∃ z : W → W → ℝ, (∀ i j, z₀ i j ≤ z i j) ∧ SubtourFeasible z := by
  obtain ⟨z, hlower, hs, hd, hn, hr, hdef, hpair⟩ :=
    split_maximum z₀ hs₀ hd₀ hn₀ hr₀ hdef₀
  have hrow := rows_eq_two_of_pair_tight hcard z hs hd hn hr hdef hpair
  refine ⟨z, hlower, ⟨hs, hd, hn, ?_, ?_⟩⟩
  · intro i
    have he : degree z i = ∑ j, z i j := by
      simp only [degree, cutWeight, crossWeight, sum_singleton]
      rw [← sum_add_sum_compl ({i} : Finset W), sum_singleton, hd, zero_add]
    rw [he, hrow]
  · intro A hA hAproper
    rw [cutWeight_eq_two_mul_card_sub hrow]
    exact hdef A hA hAproper

#print axioms exists_dominating_subtour

omit [DecidableEq W] in
/-- The metric shortcut bounds the cost of the symmetric table. -/
theorem split_price
    (c : W → W → ℝ) (p q : W → ℝ)
    (z₀ z : W → W → ℝ)
    (hc : ∀ i j, c i j ≤ p i + p j)
    (hlower : ∀ i j, z₀ i j ≤ z i j)
    (hs₀ : ∀ i j, z₀ i j = z₀ j i) (hs : ∀ i j, z i j = z j i)
    (hrow : ∀ i, ∑ j, (z i j - z₀ i j) = q i) :
    objective c z ≤ objective c z₀ + ∑ i, p i * q i := by
  let w : W → W → ℝ := fun i j ↦ z i j - z₀ i j
  have hwn : ∀ i j, 0 ≤ w i j := fun i j ↦ sub_nonneg.mpr (hlower i j)
  have hws : ∀ i j, w i j = w j i := by
    intro i j
    dsimp [w]
    rw [hs i j, hs₀ i j]
  have hwrow : ∀ i, ∑ j, w i j = q i := hrow
  have hsplit : objective c z = objective c z₀ + objective c w := by
    unfold objective
    dsimp [w]
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  have hbound : objective c w ≤ objective (fun i j ↦ p i + p j) w := by
    unfold objective
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hc i j) (hwn i j)
  have hpotential : objective (fun i j ↦ p i + p j) w = ∑ i, p i * q i := by
    have hleft : (∑ i, ∑ j, p i * w i j) = ∑ i, p i * q i := by
      simp_rw [← mul_sum, hwrow]
    have hright : (∑ i, ∑ j, p j * w i j) = ∑ i, p i * q i := by
      rw [sum_comm]
      simpa only [hws] using hleft
    unfold objective
    simp only [add_mul, sum_add_distrib, hleft, hright]
    ring
  calc
    objective c z = objective c z₀ + objective c w := hsplit
    _ ≤ objective c z₀ + objective (fun i j ↦ p i + p j) w :=
      add_le_add_left hbound _
    _ = objective c z₀ + ∑ i, p i * q i := by rw [hpotential]

#print axioms split_price

end

end FractionalCuts
