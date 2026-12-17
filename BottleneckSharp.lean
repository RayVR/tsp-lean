import BottleneckSlack
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.MetricSpace.Basic

namespace BottleneckSharp

/-- This cost on `Fin (n + 1)` is zero on the diagonal and `1 + Nat.clog 2 (Nat.dist i j)` off the diagonal. -/
def sharpCost (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  if i = j then 0 else 1 + (Nat.clog 2 (Nat.dist i.1 j.1) : ℝ)

/-- The diagonal cost of each city is zero. -/
theorem sharpCost_diag (n : ℕ) (i : Fin (n + 1)) : sharpCost n i i = 0 := by
  simp [sharpCost]

/-- The cost function is symmetric. -/
theorem sharpCost_symm (n : ℕ) (i j : Fin (n + 1)) : sharpCost n i j = sharpCost n j i := by
  by_cases h : i = j
  · subst h
    rfl
  · have h' : j ≠ i := Ne.symm h
    simp [sharpCost, h, h', Nat.dist_comm]

/-- Two different cities have a cost that is not less than one. -/
theorem sharpCost_one_le (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) : 1 ≤ sharpCost n i j := by
  simp only [sharpCost, hij, ↓reduceIte]
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.dist i.1 j.1) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Two different cities have a positive cost. -/
theorem sharpCost_pos (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) : 0 < sharpCost n i j := by
  linarith [sharpCost_one_le n hij]

/-- Each pair of cities has a cost that is not less than zero. -/
theorem sharpCost_nonneg (n : ℕ) (i j : Fin (n + 1)) : 0 ≤ sharpCost n i j := by
  by_cases h : i = j
  · simp [sharpCost, h]
  · exact le_of_lt (sharpCost_pos n h)

/-- The cost between two cities is zero if and only if they are equal. -/
theorem sharpCost_eq_zero_iff (n : ℕ) (i j : Fin (n + 1)) : sharpCost n i j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    exact (ne_of_gt (sharpCost_pos n hij)) h
  · intro h
    subst h
    exact sharpCost_diag n i

/-- The cost obeys the approximate strong triangle inequality with additive slack one. -/
theorem sharpCost_strong_triangle (n : ℕ) (i j k : Fin (n + 1)) :
    sharpCost n i k ≤ max (sharpCost n i j) (sharpCost n j k) + 1 := by
  by_cases hik : i = k
  · subst hik
    rw [sharpCost_diag]
    have hnn : 0 ≤ max (sharpCost n i j) (sharpCost n j i) :=
      le_trans (sharpCost_nonneg n i j) (le_max_left _ _)
    linarith
  by_cases hij : i = j
  · subst hij
    rw [sharpCost_diag]
    have hle : sharpCost n i k ≤ max 0 (sharpCost n i k) := le_max_right _ _
    linarith
  by_cases hjk : j = k
  · subst hjk
    rw [sharpCost_diag]
    have hle : sharpCost n i j ≤ max (sharpCost n i j) 0 := le_max_left _ _
    linarith
  simp only [sharpCost, hik, hij, hjk, ↓reduceIte]
  set a := Nat.dist i.1 j.1
  set b := Nat.dist j.1 k.1
  set d := Nat.dist i.1 k.1
  have htri : d ≤ a + b := Nat.dist.triangle_inequality i.1 j.1 k.1
  have h2m : d ≤ 2 * max a b := by
    have ha : a ≤ max a b := le_max_left a b
    have hb : b ≤ max a b := le_max_right a b
    omega
  have hm_pow : max a b ≤ 2 ^ Nat.clog 2 (max a b) :=
    Nat.le_pow_clog Nat.one_lt_two (max a b)
  have hd_pow : d ≤ 2 ^ (Nat.clog 2 (max a b) + 1) := by
    calc
      d ≤ 2 * max a b := h2m
      _ ≤ 2 * 2 ^ Nat.clog 2 (max a b) := Nat.mul_le_mul_left 2 hm_pow
      _ = 2 ^ (Nat.clog 2 (max a b) + 1) := by rw [pow_succ']
  have hclog_le : Nat.clog 2 d ≤ Nat.clog 2 (max a b) + 1 := by
    calc
      Nat.clog 2 d ≤ Nat.clog 2 (2 ^ (Nat.clog 2 (max a b) + 1)) := Nat.clog_mono_right 2 hd_pow
      _ = Nat.clog 2 (max a b) + 1 := Nat.clog_pow 2 _ Nat.one_lt_two
  have hclog_max : Nat.clog 2 (max a b) = max (Nat.clog 2 a) (Nat.clog 2 b) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (Nat.clog_mono_right 2 hab)]
    · rw [max_eq_left hba, max_eq_left (Nat.clog_mono_right 2 hba)]
  have hnat : Nat.clog 2 d ≤ max (Nat.clog 2 a) (Nat.clog 2 b) + 1 := by
    omega
  have hreal : (Nat.clog 2 d : ℝ) ≤ max (Nat.clog 2 a : ℝ) (Nat.clog 2 b : ℝ) + 1 := by
    exact_mod_cast hnat
  have hmax_add :
      max (1 + (Nat.clog 2 a : ℝ)) (1 + (Nat.clog 2 b : ℝ)) =
        1 + max (Nat.clog 2 a : ℝ) (Nat.clog 2 b : ℝ) := by
    rw [← max_add_add_left]
  linarith

/-- The cost obeys the triangle inequality. -/
theorem sharpCost_triangle (n : ℕ) (i j k : Fin (n + 1)) :
    sharpCost n i k ≤ sharpCost n i j + sharpCost n j k := by
  by_cases hij : i = j
  · subst hij
    rw [sharpCost_diag, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rw [sharpCost_diag, add_zero]
  have h1 : 1 ≤ sharpCost n i j := sharpCost_one_le n hij
  have h2 : 1 ≤ sharpCost n j k := sharpCost_one_le n hjk
  have hstrong := sharpCost_strong_triangle n i j k
  have hmax : max (sharpCost n i j) (sharpCost n j k) + 1 ≤ sharpCost n i j + sharpCost n j k := by
    rcases le_total (sharpCost n i j) (sharpCost n j k) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  exact le_trans hstrong hmax

/-- This metric space on `Fin (n + 1)` has distance equal to `sharpCost n`. -/
noncomputable def sharpMetricSpace (n : ℕ) : MetricSpace (Fin (n + 1)) where
  dist := sharpCost n
  dist_self := sharpCost_diag n
  dist_comm := sharpCost_symm n
  dist_triangle := sharpCost_triangle n
  eq_of_dist_eq_zero := fun h => (sharpCost_eq_zero_iff n _ _).mp h

/-- The distance of `sharpMetricSpace n` equals `sharpCost n`. -/
theorem sharpMetricSpace_dist (n : ℕ) (i j : Fin (n + 1)) :
    (sharpMetricSpace n).dist i j = sharpCost n i j :=
  rfl

/-- Two adjacent indices have a cost equal to one. -/
theorem sharpCost_adj (n k : ℕ) (hk : k < n) :
    sharpCost n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = 1 := by
  have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have hdist : Nat.dist k (k + 1) = 1 := by
    unfold Nat.dist
    omega
  simp [sharpCost, hne, hdist]

/-- Successive indices connect `0` to `k` at threshold one. -/
private theorem reach_succ_prefix (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      PerturbedSingleLinkage.Reach (sharpCost n) 1 0 ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => PerturbedSingleLinkage.Reach.refl 0
  | k + 1, hk => by
    have ih := reach_succ_prefix n k (Nat.le_of_succ_le hk)
    have hadj : sharpCost n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ≤ 1 :=
      le_of_eq (sharpCost_adj n k (Nat.lt_of_succ_le hk))
    exact PerturbedSingleLinkage.Reach.step ih hadj

/-- Successive indices connect `0` to `Fin.last n` at threshold one. -/
theorem reach_zero_last (n : ℕ) :
    PerturbedSingleLinkage.Reach (sharpCost n) 1 0 (Fin.last n) := by
  simpa [Fin.last] using reach_succ_prefix n n le_rfl

/-- A `Reach` path between two different cities has a threshold not less than one. -/
theorem one_le_of_reach_ne (n : ℕ) {s : ℝ} {i j : Fin (n + 1)} (hij : i ≠ j)
    (h : PerturbedSingleLinkage.Reach (sharpCost n) s i j) : 1 ≤ s := by
  induction h with
  | refl => exact absurd rfl hij
  | @step b z _ hcost ih =>
    by_cases hbz : b = z
    · subst hbz
      exact ih hij
    · exact le_trans (sharpCost_one_le n hbz) hcost

/-- If `n` is positive, the endpoints `0` and `Fin.last n` have a bottleneck cost of one. -/
theorem bottleneck_zero_last (n : ℕ) (hn : 0 < n) :
    PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) = 1 := by
  have hmem : (1 : ℝ) ∈ PerturbedSingleLinkage.heights (sharpCost n) 0 (Fin.last n) :=
    ⟨zero_le_one, reach_zero_last n⟩
  have hbdd : BddBelow (PerturbedSingleLinkage.heights (sharpCost n) 0 (Fin.last n)) :=
    ⟨0, fun _ hs => hs.1⟩
  have hle : PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) ≤ 1 :=
    csInf_le hbdd hmem
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.last] at hval
    omega
  have hge : 1 ≤ PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) :=
    le_csInf ⟨1, hmem⟩ (fun _ hs => one_le_of_reach_ne n hne hs.2)
  exact le_antisymm hle hge

/-- If `n` is positive, the direct cost between `0` and `Fin.last n` is `1 + Nat.clog 2 n`. -/
theorem sharpCost_zero_last (n : ℕ) (hn : 0 < n) :
    sharpCost n 0 (Fin.last n) = 1 + (Nat.clog 2 n : ℝ) := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.last] at hval
    omega
  simp only [sharpCost, hne, ↓reduceIte, Fin.val_zero, Fin.val_last, Nat.dist_zero_left]

/-- The direct cost between `0` and `Fin.last n` minus the bottleneck cost equals `Nat.clog 2 n`. -/
theorem sharpCost_sub_bottleneck (n : ℕ) :
    sharpCost n 0 (Fin.last n) -
      PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) =
        (Nat.clog 2 n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, sharpCost_diag, PerturbedSingleLinkage.bottleneck_diag (sharpCost_nonneg 0)]
    simp
  · rw [sharpCost_zero_last n hn, bottleneck_zero_last n hn]
    ring

/-- The cost `sharpCost n` gives equality in `BottleneckSlack.bottleneck_slack` for each `n`. -/
theorem bottleneck_slack_sharp (n : ℕ) :
    (PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) ≤
      sharpCost n 0 (Fin.last n) ∧
     sharpCost n 0 (Fin.last n) ≤
      PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) +
        (Nat.clog 2 (Fintype.card (Fin (n + 1)) - 1) : ℝ) * 1) ∧
    sharpCost n 0 (Fin.last n) =
      PerturbedSingleLinkage.bottleneck (sharpCost n) 0 (Fin.last n) +
        (Nat.clog 2 (Fintype.card (Fin (n + 1)) - 1) : ℝ) * 1 := by
  refine ⟨BottleneckSlack.bottleneck_slack (sharpCost n) 1
    (sharpCost_symm n) (sharpCost_diag n) (sharpCost_nonneg n)
    zero_le_one (sharpCost_strong_triangle n) 0 (Fin.last n), ?_⟩
  have hsub := sharpCost_sub_bottleneck n
  simp only [Fintype.card_fin, Nat.add_sub_cancel, mul_one]
  linarith

#print axioms sharpCost_diag
#print axioms sharpCost_symm
#print axioms sharpCost_one_le
#print axioms sharpCost_pos
#print axioms sharpCost_nonneg
#print axioms sharpCost_eq_zero_iff
#print axioms sharpCost_strong_triangle
#print axioms sharpCost_triangle
#print axioms sharpMetricSpace
#print axioms sharpMetricSpace_dist
#print axioms sharpCost_adj
#print axioms reach_zero_last
#print axioms one_le_of_reach_ne
#print axioms bottleneck_zero_last
#print axioms sharpCost_zero_last
#print axioms sharpCost_sub_bottleneck
#print axioms bottleneck_slack_sharp

end BottleneckSharp
