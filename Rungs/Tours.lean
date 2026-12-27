import Rungs.Point
import Rungs.Lists
import ParityTour

/-!
# A common tour list for the doubled cubic graph
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

open TSPRealTours FractionalCuts

theorem Schedule.tours {d a b : ℕ} (hs : Schedule g t d a b) (r : City V)
    (hd : 0 < d) {z : ℝ} (ha : 2 * a ≤ z * d) (hb : 2 * b ≤ z * d) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (d*q) → List (City V), (∀ i, IsTour r (l i)) ∧
      ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / (d * (q : ℝ)) ≤
        z * objective c (graphPoint 4 (graph g t)) := by
  letI : Nonempty V := ⟨r.1⟩
  letI : Nontrivial (City V) := ⟨(r.1,0),(r.1,1),by simp⟩
  obtain ⟨q,hq,L,hL,hc⟩ := hs
  choose l hl hw using fun i => parity_tour r (L i) (hL i).1
    (fun f hf => (hL i).2 f (fun j _ => hf j))
  refine ⟨q,hq,l,hl,fun c cs cz cn ct => ?_⟩
  have hh : 0 ≤ ∑ e, horizontal g t c e :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => cn _ _
  have hv : 0 ≤ ∑ x, vertical c x := sum_nonneg fun _ _ => cn _ _
  have hsum : (∑ i, pathCost c r (l i) r) ≤ ∑ i, price c (L i) :=
    sum_le_sum fun i _ => hw i c cs cz ct
  rw [hc c cz] at hsum
  rw [graphPoint_cost _ _ c cs,div_le_iff₀ (by positivity)]
  change _ ≤ z * (2 / (4 : ℕ) * price c (graph g t)) * _
  rw [graph_price]
  push_cast
  refine hsum.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right ha hh
  have h₂ := mul_le_mul_of_nonneg_right hb hv
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg (α := ℝ) q)]

/-- One list of tours for all symmetric metrics, with a common rate of five eighths. -/
theorem five_fourths (hg : Core g) (t : E → 𝔽) (r : City V) (h : Cover g (1/8)) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (8*q) → List (City V), (∀ i, IsTour r (l i)) ∧
      ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / (8 * (q : ℝ)) ≤
        5/4 * objective c (graphPoint 4 (graph g t)) := by
  simpa using (equal_schedule hg t r.1 h).tours r (by decide) (z := 5/4)
    (by norm_num) (by norm_num)

/-- This bound applies to every simple bridgeless cubic base. -/
theorem strict (hg : Core g) (t : E → 𝔽) (r : City V)
    {m : ℕ} (hm : 32 ≤ m) (hn : Fintype.card V ≤ m) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (6*m*q) → List (City V), (∀ i, IsTour r (l i)) ∧
      ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / (6 * (m : ℝ) * q) ≤
        (4/3 - 8/(3*m)) * objective c (graphPoint 4 (graph g t)) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha : 2 * ((4*m-8 : ℕ) : ℝ) = (4/3 - 8/(3*(m : ℝ))) * ((6*m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 8 ≤ 4*m)]
    push_cast
    field_simp
    ring
  have hb : 2 * ((3*m+24 : ℕ) : ℝ) ≤ 2 * ((4*m-8 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)
  simpa using (strict_schedule hg t r.1 hm hn).tours r (by omega) ha.le (hb.trans_eq ha)

#print axioms five_fourths
#print axioms strict

end
end RailBridge.Rungs
