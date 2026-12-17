import ChainWeights

/-!
# Cut weight in the leaf graph

The `outside` cut adds the weights on pairs of leaves.
If this cut is less than one, all leaves are on the same side of the cut.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives

variable {h : ℕ}

/-- The `outside` cut is zero or more for each vertex set. -/
theorem outside_nonneg (S : Finset (City h)) : 0 ≤ outside S := by
  unfold outside
  refine div_nonneg (sum_nonneg fun j _ => sum_nonneg fun k _ => ?_) (by norm_num)
  refine mul_nonneg (delta_nonneg S (.inr j) (.inr k)) ?_
  unfold outer
  split_ifs
  · positivity
  · norm_num

/-- If the `outside` cut is less than one, all leaves are on the same side of `S`. -/
theorem outside_small (hc : (leaves h).card = h + 2) (S : Finset (City h))
    (hlt : outside S < 1) :
    ∀ j ∈ leaves h, ∀ k ∈ leaves h, (Sum.inr j ∈ S ↔ Sum.inr k ∈ S) := by
  let A := (leaves h).filter (fun j => Sum.inr j ∈ S)
  let B := (leaves h).filter (fun j => Sum.inr j ∉ S)
  have hsum : outside S = ((A.card : ℝ) * (B.card : ℝ)) / ((h : ℝ) + 1) := by
    unfold outside
    have hrestrict :
        (∑ j : Tooth h, ∑ k : Tooth h, delta S (.inr j) (.inr k) * outer j k) =
          ∑ j ∈ leaves h, ∑ k ∈ leaves h, delta S (.inr j) (.inr k) * outer j k := by
      rw [← sum_subset (subset_univ (leaves h))]
      · refine sum_congr rfl fun j _ => ?_
        rw [← sum_subset (subset_univ (leaves h))]
        intro k _ hk
        simp [outer, hk]
      · intro j _ hj
        exact sum_eq_zero fun k _ => by simp [outer, hj]
    rw [hrestrict]
    have hinnerA : ∀ j ∈ A,
        (∑ k ∈ leaves h, delta S (.inr j) (.inr k) * outer j k) =
          (B.card : ℝ) * (1 / ((h : ℝ) + 1)) := by
      intro j hj
      obtain ⟨hjl, hjS⟩ := mem_filter.mp hj
      rw [← sum_filter_add_sum_filter_not (leaves h) (fun k => Sum.inr k ∈ S)]
      have h0 : ∑ k ∈ A, delta S (.inr j) (.inr k) * outer j k = 0 :=
        sum_eq_zero fun k hk => by simp [delta, hjS, (mem_filter.mp hk).2]
      have h1 : ∑ k ∈ B, delta S (.inr j) (.inr k) * outer j k =
          ∑ _k ∈ B, (1 / ((h : ℝ) + 1)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hkl, hkS⟩ := mem_filter.mp hk
        have hne : j ≠ k := fun hjk => hkS (hjk ▸ hjS)
        simp [delta, outer, hjl, hkl, hjS, hkS, hne]
      rw [show (leaves h).filter (fun k => Sum.inr k ∈ S) = A from rfl,
          show (leaves h).filter (fun k => ¬ Sum.inr k ∈ S) = B from rfl,
          h0, zero_add, h1, sum_const, nsmul_eq_mul]
    have hinnerB : ∀ j ∈ B,
        (∑ k ∈ leaves h, delta S (.inr j) (.inr k) * outer j k) =
          (A.card : ℝ) * (1 / ((h : ℝ) + 1)) := by
      intro j hj
      obtain ⟨hjl, hjS⟩ := mem_filter.mp hj
      rw [← sum_filter_add_sum_filter_not (leaves h) (fun k => Sum.inr k ∈ S)]
      have h0 : ∑ k ∈ B, delta S (.inr j) (.inr k) * outer j k = 0 :=
        sum_eq_zero fun k hk => by simp [delta, hjS, (mem_filter.mp hk).2]
      have h1 : ∑ k ∈ A, delta S (.inr j) (.inr k) * outer j k =
          ∑ _k ∈ A, (1 / ((h : ℝ) + 1)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hkl, hkS⟩ := mem_filter.mp hk
        have hne : j ≠ k := fun hjk => hjS (hjk ▸ hkS)
        simp [delta, outer, hjl, hkl, hjS, hkS, hne]
      rw [show (leaves h).filter (fun k => Sum.inr k ∈ S) = A from rfl,
          show (leaves h).filter (fun k => ¬ Sum.inr k ∈ S) = B from rfl,
          h0, add_zero, h1, sum_const, nsmul_eq_mul]
    rw [← sum_filter_add_sum_filter_not (leaves h) (fun j => Sum.inr j ∈ S)]
    rw [show (leaves h).filter (fun j => Sum.inr j ∈ S) = A from rfl,
        show (leaves h).filter (fun j => ¬ Sum.inr j ∈ S) = B from rfl]
    rw [sum_congr rfl hinnerA, sum_congr rfl hinnerB, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hcard : A.card + B.card = h + 2 := by
    simpa [A, B, hc] using filter_card_add_filter_neg_card_eq_card (s := leaves h)
      (p := fun j => Sum.inr j ∈ S)
  have hside : A.card = 0 ∨ B.card = 0 := by
    by_contra hne
    push_neg at hne
    have ha : 1 ≤ A.card := Nat.pos_of_ne_zero hne.1
    have hb : 1 ≤ B.card := Nat.pos_of_ne_zero hne.2
    have hprod : h + 1 ≤ A.card * B.card := by nlinarith
    have hprodR : (h : ℝ) + 1 ≤ (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hprod
    have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hge : 1 ≤ outside S := by
      rw [hsum]
      exact (one_le_div hpos).mpr hprodR
    linarith
  intro j hj k hk
  rcases hside with hA | hB
  · have hA0 : A = ∅ := card_eq_zero.mp hA
    have hjS : Sum.inr j ∉ S := fun hmem =>
      not_mem_empty j (hA0 ▸ mem_filter.mpr ⟨hj, hmem⟩)
    have hkS : Sum.inr k ∉ S := fun hmem =>
      not_mem_empty k (hA0 ▸ mem_filter.mpr ⟨hk, hmem⟩)
    exact ⟨fun hmem => (hjS hmem).elim, fun hmem => (hkS hmem).elim⟩
  · have hB0 : B = ∅ := card_eq_zero.mp hB
    have hjS : Sum.inr j ∈ S := by
      by_contra hmem
      exact not_mem_empty j (hB0 ▸ mem_filter.mpr ⟨hj, hmem⟩)
    have hkS : Sum.inr k ∈ S := by
      by_contra hmem
      exact not_mem_empty k (hB0 ▸ mem_filter.mpr ⟨hk, hmem⟩)
    exact ⟨fun _ => hkS, fun _ => hjS⟩

#print axioms outside_nonneg
#print axioms outside_small

end CliqueChain
