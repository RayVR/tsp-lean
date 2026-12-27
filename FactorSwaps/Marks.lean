import FactorSwaps.Outside

/-!
# A mean weight bound for pairs of even factors

Each vertex supplies one twelfth in each factor, plus any extra
weight for short cycles. The mean of the sum can be as large as
seven thirty-sevenths for a tour ratio of four thirds.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

open CycleMixture TSPRealTours FractionalCuts

variable {I : Type} [Fintype I] {p : I → ℝ} {F : I → Finset E}
    {u w : I → V → ℝ} {L : ℝ}

omit [DecidableEq E] in
theorem paired_fits (hg : Quartic g) (hs : ShortSides g (3*L/4)) (hL : 6 ≤ L) :
    Fits g (fun _ => 2/L) (3/2) ((24*L-80)/(43*L-80)) ((6*L-1)/(43*L-80)) := by
  have hp : 0 < L := by linarith
  have hc : 3/2 ≤ 2*(3*L/4)/L := (le_div_iff₀ hp).mpr (by linarith)
  have ht := hs.capped_fits hg (by linarith) hp hc
  rwa [show 32*(3*L/4)-80 = 24*L-80 by ring,
    show 32*(3*L/4)+19*L-80 = 43*L-80 by ring, show 8*(3*L/4)-1 = 6*L-1 by ring] at ht

private theorem charge_bound (hg : Quartic g) (hs : ShortSides g (3*L/4)) (hL : 6 ≤ L)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, Two g (F i)) (hy : ∀ i, Two g (univ \ F i))
    (he : ∀ i, EvenParts g (F i)) (hf : ∀ i, EvenParts g (univ \ F i))
    (B : Finset V) (hb : (∑ _ ∈ B, (2:ℝ)/L) ≤ ∑ _ ∈ univ \ B, (2:ℝ)/L) :
    min (∑ _ ∈ B, (2:ℝ)/L)
      (∑ i, p i * (2 - rebate g (F i) B - rebate g (univ \ F i) B)) ≤ 3/2 := by
  by_cases h : 10 ≤ (border g B).card
  · refine (min_le_right _ _).trans ?_
    calc
      _ ≤ ∑ i, p i * (3/2) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pair_rebate (hx i) (hy i) (he i) (hf i) h) (hp i)
      _ = _ := by rw [← sum_mul,ht,one_mul]
  have ht' := hs.light hg (by linarith) (by positivity) B hb (lt_of_not_ge h)
  refine (min_le_left _ _).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact (div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith)

/-- Give each factor component one unit or more. The two lower bounds on
each vertex ensure a joint discount of one half from the even orders. -/
theorem even_factor_tours [Nontrivial V] (r : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g (3*L/4)) (hL : 6 ≤ L)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, Two g (F i)) (hy : ∀ i, Two g (univ \ F i))
    (he : ∀ i, EvenParts g (F i)) (hf : ∀ i, EvenParts g (univ \ F i))
    (hu : ∀ i, Covers g (F i) (u i)) (hw : ∀ i, Covers g (univ \ F i) (w i))
    (hu' : ∀ i z, 1/12 ≤ u i z) (hw' : ∀ i z, 1/12 ≤ w i z)
    (hm : ∀ z, ∑ i, p i * (u i z + w i z) ≤ 2/L) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (55*L-82)/(43*L-80) * objective c (graphPoint 4 g) := by
  have hd : 0 < 43*L-80 := by linarith
  have h0 : 0 ≤ (24*L-80)/(43*L-80) := div_nonneg (by linarith) hd.le
  have ha : (24*L-80)/(43*L-80) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hb : 0 ≤ (6*L-1)/(43*L-80) := div_nonneg (by linarith) hd.le
  have heq : (55*L-82)/(43*L-80) = 1 + 2*((6*L-1)/(43*L-80)) := by
    field_simp
    ring
  rw [heq]
  exact ⟨hg.feasible hl,(paired_fits hg hs hL).tours r (quartic_joins hg)
    (CycleMidpoint.quartic_even hg) h0 ha hb hp ht (fun i => evenState_of_deg_two (hx i))
    hu hw hm (fun i => outside_credit g (F i) (hu' i))
    (fun i => outside_credit g (univ \ F i) (hw' i))
    (charge_bound hg hs hL hp ht hx hy he hf)⟩

theorem strict_even_ratio (hL : 74/7 < L) : (55*L-82)/(43*L-80) < 4/3 :=
  (div_lt_iff₀ (by linarith : 0 < 43*L-80)).mpr (by linarith)

#print axioms even_factor_tours
#print axioms strict_even_ratio

end
end RailBridge.FactorSwap
