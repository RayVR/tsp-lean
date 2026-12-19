import MetricMaximum
import MetricWalkBudget

/-!
# A worst metric for integer walk budgets

An optimal integral ratio for the walks is also the exact metric ratio.
A worst metric certifies the optimal ratio.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours TourHull CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem initial_gap (hn : 3 ≤ Fintype.card V) (r : V)
    (x : V → V → ℝ) (l : List V) (hl : IsTour r l) :
    0 * objective (delta {r}) x < pathCost (delta {r}) r l r := by
  obtain ⟨z,hz,he⟩ := mem_of_tour hn hl
  have hne : ({r} : Finset V) ≠ univ := by
    intro h
    have := congrArg Finset.card h
    rw [card_singleton, card_univ] at this
    omega
  rw [zero_mul, ← he _ (delta_symm _), objective_delta hz.1.symm]
  exact lt_of_lt_of_le (by norm_num) (hz.1.subtour _ (singleton_nonempty _) hne)

/-- A lower bound on each integral walk budget gives the same lower bound
on all tours for one metric. -/
theorem metric_of_walk_lower_bound (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x) {d : ℕ} (hd : 0 < d)
    (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m) {p q : ℕ} (hq : 0 < q)
    (hlower : ∀ {m b : ℕ}, WalkPacking x m b → p * m ≤ q * b) :
    ∃ c : V → V → ℝ, (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
      (∀ i j k, c i k ≤ c i j + c j k) ∧ objective c x = 1 ∧
      ∀ l, IsTour r l → (p : ℝ) / q ≤ pathCost c r l r := by
  obtain ⟨c,t,h0,hs,_,ht,hcx,htpos,hmin,_,hall⟩ :=
    metric_maximum hn r hx (delta {r}) (by simp [delta]) (delta_symm _)
      (delta_nonneg _) (delta_triangle _) 0 (initial_gap hn r x)
  refine ⟨c,hs,h0,ht,hcx,fun l hl => ?_⟩
  obtain ⟨z,hz,he⟩ := mem_of_tour hn hl
  rw [← he c hs]
  refine le_trans ?_ (hmin z hz)
  by_contra! hlt
  obtain ⟨s,hst,hsp⟩ := exists_rat_btwn
    (show t / 2 < ((p : ℝ) / q) / 2 by linarith)
  have hspos : 0 < s := Rat.cast_pos.mp (lt_trans (by positivity) hst)
  let a := s.num.toNat
  have ha : (a : ℝ) = (s.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hspos.le)
  have hsa : 2 * (a : ℝ) / s.den = 2 * (s : ℝ) := by
    rw [ha, Rat.cast_def, mul_div_assoc]
  obtain ⟨k,hk,hf⟩ := walk_packing_of_metric r hx hd hden a s.den s.den_pos (by
    intro C hCs hC0 hCn hCt
    obtain ⟨y,hy,hyc⟩ := hall C hC0 hCs hCn hCt
    obtain ⟨L,hL,hcost⟩ := hy.2.2
    rw [hcost C hCs] at hyc
    rw [hsa]
    exact ⟨L,hL,hyc.trans (mul_le_mul_of_nonneg_right
      (by linarith) (objective_nonneg_of_entries hx hCn))⟩)
  have hf' : WalkPacking x (s.den * (d * k)) ↑(2 * a * (d * k)) := by
    push_cast
    exact hf
  have hle := hlower hf'
  rw [← mul_assoc, ← mul_assoc q] at hle
  have hle' := Nat.le_of_mul_le_mul_right hle (Nat.mul_pos hd hk)
  have hr : (p : ℝ) / q ≤ 2 * (a : ℝ) / s.den := by
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast s.den_pos)).mpr
    rw [mul_comm (2 * (a : ℝ))]
    exact_mod_cast hle'
  rw [hsa] at hr
  linarith

#print axioms metric_of_walk_lower_bound

end RailBridge.Subdivision
