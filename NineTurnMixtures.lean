import NineTurnData
import TourCertificate
import TurnBalance

/-!
# Two exact tour mixtures on the same subtour point

The first array assigns one unordered pair to each city.
The second array uses each incident edge in proportion to its subtour weight.
-/

namespace NineTurns

open Finset FractionalCuts TourHull TourCertificate TSPRealTours

noncomputable section

private def choice : Fin 9 → Fin 9 × Fin 9 :=
  ![(5, 7), (2, 4), (1, 7), (2, 8), (1, 6), (0, 6), (7, 8), (2, 4), (3, 5)]

private def singleCount (v a b : Fin 9) : ℕ :=
  edgeUse (choice v).1 (choice v).2 a b

def singleTurn (v a b : Fin 9) : ℝ := singleCount v a b / (11 : ℝ)

private def pairs : Fin 9 → Fin 3 → Fin 9 × Fin 9 :=
  ![![(3, 5), (3, 5), (5, 7)],
    ![(2, 4), (2, 4), (4, 8)],
    ![(1, 7), (1, 7), (3, 7)],
    ![(0, 8), (0, 8), (2, 8)],
    ![(1, 6), (1, 6), (1, 7)],
    ![(0, 6), (0, 6), (0, 8)],
    ![(4, 5), (4, 5), (7, 8)],
    ![(0, 2), (2, 4), (2, 6)],
    ![(1, 3), (3, 5), (3, 6)]]

private def pairCount (v a b : Fin 9) : ℕ :=
  ∑ i, edgeUse (pairs v i).1 (pairs v i).2 a b

def pairing (v a b : Fin 9) : ℝ := pairCount v a b / (3 : ℝ)

private def singleTours : Fin 10 → List (Fin 9) := ![
  [3, 2, 7, 4, 1, 8, 6, 5],
  [3, 8, 1, 2, 7, 4, 6, 5],
  [3, 8, 1, 4, 2, 7, 6, 5],
  [3, 8, 2, 7, 1, 4, 6, 5],
  [3, 8, 5, 6, 4, 1, 2, 7],
  [3, 8, 6, 4, 1, 2, 7, 5],
  [3, 8, 7, 2, 1, 4, 6, 5],
  [5, 3, 8, 6, 4, 1, 2, 7],
  [5, 8, 3, 2, 1, 4, 6, 7],
  [5, 8, 3, 2, 7, 4, 1, 6]]

private def singleWeights : Fin 10 → ℕ :=
  ![1, 1, 2, 1, 1, 1, 1, 1, 1, 1]

private def pairTours : Fin 19 → List (Fin 9) := ![
  [2, 7, 6, 4, 1, 3, 8, 5],
  [3, 2, 7, 4, 1, 8, 6, 5],
  [3, 7, 2, 1, 4, 6, 8, 5],
  [3, 8, 1, 2, 7, 4, 6, 5],
  [3, 8, 1, 4, 2, 7, 6, 5],
  [3, 8, 1, 4, 7, 2, 6, 5],
  [3, 8, 2, 1, 4, 7, 6, 5],
  [3, 8, 4, 1, 2, 7, 6, 5],
  [3, 8, 5, 6, 4, 1, 2, 7],
  [3, 8, 6, 4, 1, 2, 7, 5],
  [3, 8, 6, 7, 2, 1, 4, 5],
  [3, 8, 7, 2, 1, 4, 6, 5],
  [5, 3, 8, 6, 4, 1, 2, 7],
  [5, 6, 4, 1, 7, 2, 3, 8],
  [5, 6, 4, 1, 8, 3, 2, 7],
  [5, 6, 8, 3, 2, 1, 4, 7],
  [5, 8, 3, 2, 1, 4, 6, 7],
  [5, 8, 3, 2, 7, 4, 1, 6],
  [5, 8, 3, 6, 4, 1, 2, 7]]

private def pairWeights : Fin 19 → ℕ :=
  ![2, 4, 2, 6, 6, 2, 2, 2, 6, 2, 4, 2, 6, 6, 1, 1, 3, 4, 2]

private theorem listed {n : ℕ} (L : Fin n → List (Fin 9)) (w : Fin n → ℕ)
    (F : Fin 9 → Fin 9 → Fin 9 → ℕ) (d k : ℕ)
    (hl : ∀ i, (L i).Nodup ∧ 0 ∉ L i ∧ ∀ v, v = 0 ∨ v ∈ L i)
    (hd : 0 < d) (hw : ∑ i, w i = d)
    (hm : ∀ a b, k * weight a b + ∑ v, F v a b =
      (∑ i, w i * pathEdgeCount a b 0 (L i) 0) + (∑ i, F a b i) + ∑ i, F b a i)
    {t : ℝ} {T : Fin 9 → Fin 9 → Fin 9 → ℝ}
    (ht : d * t = 3 * k) (hF : ∀ v a b, d * T v a b = F v a b) :
    residual (fun a b => t * x a b) T ∈ convexHull ℝ (points (0 : Fin 9)) := by
  apply mem_convexHull_of_scaled_tours (by decide) 0 d hd w L hl hw
  intro a b
  have he := congrArg (Nat.cast : ℕ → ℝ) (hm a b)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at he
  simp only [tourEdge_eq_count, FractionalCuts.residual, used, joined, mul_add, mul_sub,
    mul_sum, hF, ← mul_assoc, ht, x]
  linarith

/-- Each positive turn uses two edges of positive subtour weight. -/
theorem single_properties :
    (∀ v a b, 0 ≤ singleTurn v a b) ∧
    (∀ v a b, singleTurn v a b = singleTurn v b a) ∧
    (∀ v a, singleTurn v a a = 0) ∧
    ∀ v a b, 0 < singleTurn v a b → 0 < x v a ∧ 0 < x v b := by
  have hs : ∀ v a b, singleCount v a b = singleCount v b a := by decide +kernel
  have hd : ∀ v a, singleCount v a a = 0 := by decide +kernel
  have hp : ∀ v a b, 0 < singleCount v a b → 0 < weight v a ∧ 0 < weight v b := by
    decide +kernel
  refine ⟨fun v a b => by unfold singleTurn; positivity,
    fun v a b => by rw [singleTurn, singleTurn, hs], fun v a => by simp [singleTurn, hd], ?_⟩
  intro v a b h
  have hcount : 0 < singleCount v a b := by
    by_contra! hn
    simp [singleTurn, Nat.eq_zero_of_le_zero hn] at h
  obtain ⟨ha, hb⟩ := hp v a b hcount
  unfold x
  constructor <;> positivity

/-- Eleven tours, with multiplicity, realize the residual at factor 12/11. -/
theorem single_hull :
    residual (fun a b => (12/11) * x a b) singleTurn ∈ convexHull ℝ (points (0 : Fin 9)) := by
  apply listed singleTours singleWeights singleCount 11 4
  · decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  · norm_num
  intro v a b
  simp only [singleTurn, Nat.cast_ofNat]
  ring

/-- Sixty-three tours realize the residual for the second array. -/
theorem pair_hull :
    residual (fun a b => (23/21) * x a b) (fun v a b => 2/21 * pairing v a b) ∈
      convexHull ℝ (points (0 : Fin 9)) := by
  apply listed pairTours pairWeights (fun v a b => 2 * pairCount v a b) 63 23
  · decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  · norm_num
  intro v a b
  simp only [pairing, Nat.cast_ofNat, Nat.cast_mul]
  ring

/-- The second array uses a full pairing with all subset bounds. -/
theorem pairing_balanced : Paired x pairing ∧ ∀ S ∈ sides (Fin 9), defect pairing S ≤ 0 := by
  have hs : ∀ v a b, pairCount v a b = pairCount v b a := by decide +kernel
  have hd : ∀ v a, pairCount v a a = 0 := by decide +kernel
  have hr : ∀ v a, ∑ b, pairCount v a b = weight v a := by decide +kernel
  have hrows (v a : Fin 9) : used pairing v a = x v a := by
    simp only [used, pairing, ← sum_div, ← Nat.cast_sum, hr, x]
  refine ⟨⟨⟨fun v a b => by unfold pairing; positivity,
    fun v a b => by rw [pairing, pairing, hs], fun v a => by simp [pairing, hd],
    fun v a => by simp [hrows], ?_⟩, hrows⟩, ?_⟩
  · intro S h
    simp [ProtectedCut] at h
  intro S hS
  obtain ⟨_, hlo, hne⟩ := mem_filter.mp hS
  have hcuts : ∀ A : Finset (Fin 9), A ≠ univ →
      (∑ v ∈ A, ∑ a ∈ A, ∑ b ∈ A, pairCount v a b) ≤ 6 * (A.card - 2) := by
    decide +kernel
  have hl := Nat.cast_le (α := ℝ) |>.mpr (hcuts S hne)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlo] at hl
  simp only [defect, tripleMass, pairing, ← sum_div]
  linarith

#print axioms pairing_balanced
#print axioms single_properties
#print axioms single_hull
#print axioms pair_hull

end
end NineTurns
