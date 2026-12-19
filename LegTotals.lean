import RingData
import FractionalCuts
import Mathlib.Data.Fintype.BigOperators

/-!
# Leg totals on a tight chain of blocks

Each column has a tight cut on each upper segment.
The edge weight is zero between columns that are not adjacent.
This file shows the row sum equation and shows that each `incoming` bundle and each `outgoing` bundle has total weight `1`.
-/

open scoped BigOperators

namespace TightChain

/-- Give the total edge weight from vertex `v` in column `i` to column `i + 1`. -/
noncomputable def outgoing {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i : Fin n) (v : W i) : ℝ :=
  ∑ w : W (i + 1), x ⟨i, v⟩ ⟨i + 1, w⟩

/-- Give the total edge weight from vertex `v` in column `i` to column `i - 1`. -/
noncomputable def incoming {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i : Fin n) (v : W i) : ℝ :=
  ∑ w : W (i - 1), x ⟨i, v⟩ ⟨i - 1, w⟩

/-- Calculate the cut weight of a disjoint union from the two cuts and their cross weight. -/
private lemma cutWeight_union_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    {A B : Finset V} (hdisj : Disjoint A B) :
    FractionalCuts.cutWeight x A + FractionalCuts.cutWeight x B =
      FractionalCuts.cutWeight x (A ∪ B) + 2 * FractionalCuts.crossWeight x A B := by
  have hpos := FractionalCuts.posimodularity hsym A Bᶜ
  have hABc : A \ Bᶜ = ∅ := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_compl, not_not, Finset.not_mem_empty, iff_false]
    intro h
    exact Finset.disjoint_left.mp hdisj h.1 h.2
  have hBcA : Bᶜ \ A = (A ∪ B)ᶜ := by
    ext u
    simp [and_comm]
  have hAint : A ∩ Bᶜ = A := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_compl, and_iff_left_iff_imp]
    intro hu
    exact Finset.disjoint_left.mp hdisj hu
  have hAuBc : (A ∪ Bᶜ)ᶜ = B := by
    ext u
    simp only [Finset.mem_compl, Finset.mem_union, not_or, not_not, and_iff_right_iff_imp]
    intro hu
    exact Finset.disjoint_right.mp hdisj hu
  have hcut_empty : FractionalCuts.cutWeight x (∅ : Finset V) = 0 := by
    simp [FractionalCuts.cutWeight, FractionalCuts.crossWeight]
  rw [FractionalCuts.cutWeight_compl hsym B, hABc, hBcA, hAint, hAuBc, hcut_empty,
    FractionalCuts.cutWeight_compl hsym (A ∪ B), zero_add] at hpos
  exact hpos

/-- Show the row sum equation and unit totals for `incoming` and `outgoing` bundles on each column. -/
theorem leg_totals
    {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) :
    (∀ i v, incoming x i v + outgoing x i v + (∑ u, x ⟨i, v⟩ ⟨i, u⟩) = 2) ∧
    (∀ i, ∑ v, incoming x i v = 1) ∧ (∀ i, ∑ v, outgoing x i v = 1) := by
  let B : Fin n → Finset (Σ k, W k) := fun i =>
    Finset.univ.image (Sigma.mk i : W i → Σ k, W k)
  have hrow : ∀ (i : Fin n) (v : W i),
      incoming x i v + outgoing x i v + (∑ u : W i, x ⟨i, v⟩ ⟨i, u⟩) = 2 := by
    intro i v
    let f : Fin n → ℝ := fun j => ∑ w : W j, x ⟨i, v⟩ ⟨j, w⟩
    have hsum : ∑ j : Fin n, f j = 2 := by
      have htot := hx.row_sum ⟨i, v⟩
      rwa [Fintype.sum_sigma] at htot
    have hthree : ∑ j : Fin n, f j = f (i - 1) + f (i + 1) + f i := by
      rw [show f (i - 1) + f (i + 1) + f i = f i + f (i + 1) + f (i - 1) by ring]
      refine PrismBarrier.fin_sum_three_neighbors hn i f ?_
      intro j h1 h2 h3
      exact Finset.sum_eq_zero fun w _ => hs i j v w h1 h2 h3
    simpa [f, incoming, outgoing] using hthree.symm.trans hsum
  have hcut_B : ∀ i : Fin n, FractionalCuts.cutWeight x (B i) = 2 := by
    intro i
    let m : W i := Finset.univ.min' ⟨⊤, Finset.mem_univ ⊤⟩
    have hfilt : (Finset.univ.filter fun t : W i => m ≤ t) = Finset.univ := by
      ext t
      simp [m, Finset.min'_le]
    simpa [B, hfilt] using ht i m
  have hcut_eq : ∀ i : Fin n,
      FractionalCuts.cutWeight x (B i) =
        (∑ v : W i, incoming x i v) + (∑ v : W i, outgoing x i v) := by
    intro i
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsplit : (∑ q ∈ B i, x ⟨i, v⟩ q) + (∑ q ∈ (B i)ᶜ, x ⟨i, v⟩ q) = 2 := by
      rw [Finset.sum_add_sum_compl, hx.row_sum ⟨i, v⟩]
    have hinner : ∑ q ∈ B i, x ⟨i, v⟩ q = ∑ u : W i, x ⟨i, v⟩ ⟨i, u⟩ := by
      rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    linarith [hrow i v]
  have hcross_eq : ∀ i j : Fin n,
      FractionalCuts.crossWeight x (B i) (B j) = ∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ := by
    intro i j
    unfold FractionalCuts.crossWeight
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
  have hcross_le : ∀ i : Fin n, FractionalCuts.crossWeight x (B i) (B (i + 1)) ≤ 1 := by
    intro i
    have hdisj : Disjoint (B i) (B (i + 1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨v, _, hv⟩
      exact PrismBarrier.add_one_ne_self hn i (congrArg Sigma.fst hv)
    have hne : (B i ∪ B (i + 1)).Nonempty :=
      ⟨⟨i, ⊤⟩, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⊤, Finset.mem_univ ⊤, rfl⟩)⟩
    have huniv : B i ∪ B (i + 1) ≠ Finset.univ := by
      intro h
      have hmem : (⟨i - 1, ⊤⟩ : Σ k, W k) ∈ B i ∪ B (i + 1) := by
        rw [h]
        exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, _, hu⟩
        exact PrismBarrier.sub_one_ne_self hn i (congrArg Sigma.fst hu).symm
      · rcases Finset.mem_image.mp h2 with ⟨u, _, hu⟩
        exact PrismBarrier.add_one_ne_sub_one hn i (congrArg Sigma.fst hu)
    have hsub := hx.subtour (B i ∪ B (i + 1)) hne huniv
    have hunion := cutWeight_union_of_disjoint hx.symm hdisj
    linarith [hcut_B i, hcut_B (i + 1)]
  have hout_le : ∀ i : Fin n, (∑ v : W i, outgoing x i v) ≤ 1 := by
    intro i
    simpa [outgoing, hcross_eq] using hcross_le i
  have hin_le : ∀ i : Fin n, (∑ v : W i, incoming x i v) ≤ 1 := by
    intro i
    have hsym := FractionalCuts.crossWeight_symm hx.symm (B i) (B (i - 1))
    have hstep : B ((i - 1) + 1) = B i := by rw [sub_add_cancel]
    have hle : FractionalCuts.crossWeight x (B i) (B (i - 1)) ≤ 1 := by
      rw [hsym, ← hstep]
      exact hcross_le (i - 1)
    simpa [incoming, hcross_eq] using hle
  refine ⟨hrow, ?_, ?_⟩
  · intro i
    linarith [hcut_B i, hcut_eq i, hin_le i, hout_le i]
  · intro i
    linarith [hcut_B i, hcut_eq i, hin_le i, hout_le i]

#print axioms leg_totals

end TightChain
