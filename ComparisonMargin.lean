import RowOverlap
import AffordableTest
import LiveRoot

/-!
# The cost of separation for all rows at once

Start with the price of the comparison on agreement, relative to
separation. Subtract the excess of the row over the minimum for its
root state. A positive remainder requires agreement. The remainder
applies to each coloring, independently of the distribution.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {G : E → W × W}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {c m : (E → Bool) → ℝ}
    {ρ γ δ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {e f : E} {q : J → ℝ} {a : J → E → Bool} {F : J → Finset E}

/-- The margin reaches its upper bound on the support of the optimum. -/
theorem BalancedTest.comparison_margin [Fintype V] (hg : Quartic g)
    (h : BalancedTest g u r s w (fun y => c y + γ * (2 - 3 * diff (y e) (y f))) ρ p x H)
    (o : Rest u) :
    ∃ m : (E → Bool) → ℝ,
      LevelCharge g (interior (rootGraph u g) o) u r s w (fun y => c y + m y - γ) (6 * ρ - 1) ∧
      (∀ y, m y ≤ if y e = y f then 3 * γ else 0) ∧
      ∀ i, 0 < p i → m (x i) = if x i e = x i f then 3 * γ else 0 := by
  haveI : Nonempty (Rest u) := ⟨o⟩
  obtain ⟨B,hB,hle,heq⟩ := h.level_charge (interior_connected (root_quartic u hg) o)
    (fun _ => ⟨fun h => rootGraph_away.mp (away_of_interior h),
      fun h => (rootGraph_away.mpr h).interior o⟩)
  let m y := B y - c y + γ
  refine ⟨m,?_,fun y => ?_,fun i hi => ?_⟩
  · rwa [show (fun y => c y + m y - γ) = B by funext y; unfold m; ring]
  · have hb := hle y
    unfold m
    unfold diff at hb
    split_ifs at hb ⊢ <;> linarith only [hb]
  unfold m
  rw [heq i hi]
  unfold diff
  split <;> ring

namespace LevelCharge

variable (h : LevelCharge g G u r s w (fun y => c y + m y - γ) δ)
    (hd : ∀ y, m y ≤ if y e = y f then 3 * γ else 0)
include h

/-- Each affordable distribution pays the same lower bound in margins
and ordinary charges. The bound allows either sign of the mean charge. -/
theorem margin_mean (b : AffordableTest g u r s q a F) :
    δ + γ ≤ (∑ i, q i * c (a i)) + ∑ i, q i * m (a i) := by
  have hc := h.floor.charge_gap b
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,b.mass.2,one_mul] at hc
  linarith only [hc]

include hd

/-- The same set of colorings takes more than a third of every
affordable law with nonpositive mean ordinary charge. -/
theorem margin_mass (b : AffordableTest g u r s q a F) (hc : (∑ i, q i * c (a i)) ≤ 0)
    (hl : 0 < γ) (hδ : 0 < δ) :
    let M := univ.filter fun i => δ < m (a i)
    γ + δ * sep q a e f - (∑ i, q i * c (a i)) + (1 - 6 * (∑ i, q i * ∑ d ∈ F i, w d)) ≤
      (3 * γ - δ) * (∑ i ∈ M, q i) ∧ 1/3 < ∑ i ∈ M, q i := by
  classical
  intro M
  have hm (i) : q i * m (a i) + δ * (q i * diff (a i e) (a i f)) ≤
      q i * δ + (3 * γ - δ) * (if i ∈ M then q i else 0) := by
    have he := hd (a i)
    by_cases hi : i ∈ M
    · have hlo : δ < m (a i) := (mem_filter.mp hi).2
      have heq : a i e = a i f := by
        by_contra hn
        rw [if_neg hn] at he
        linarith only [he,hlo,hδ]
      rw [if_pos heq] at he
      rw [if_pos hi,diff,if_pos heq]
      linarith only [mul_le_mul_of_nonneg_left he (b.mass.1 i)]
    have ht : m (a i) ≤ δ := le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ _,ht⟩)
    rw [if_neg hi,diff]
    split
    · simpa using mul_le_mul_of_nonneg_left ht (b.mass.1 i)
    next hn =>
      rw [if_neg hn] at he
      linarith only [mul_le_mul_of_nonneg_left he (b.mass.1 i)]
  have hmean := sum_le_sum (s := univ) fun i _ => hm i
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,b.mass.2,one_mul,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at hmean
  have hb := h.floor.alternative b.mass b.even b.root b.away
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,b.mass.2,one_mul,
    h.total] at hb
  have hp : 0 ≤ (∑ i ∈ M, q i) := sum_nonneg fun i _ => b.mass.1 i
  have hs : 0 ≤ sep q a e f := sum_nonneg fun i _ => mul_nonneg (b.mass.1 i)
    (by unfold diff; split <;> norm_num)
  have hw := b.price h.floor.nonneg
  rw [h.total] at hw
  constructor
  · unfold sep rate
    linarith only [hmean,hb]
  have hle : γ ≤ (3 * γ - δ) * (∑ i ∈ M, q i) := by
    have ht := mul_nonneg hδ.le hs
    unfold sep rate at ht
    linarith only [hmean,hb,ht,hw,hc]
  have hp' := pos_of_mul_pos_left (hl.trans_le hle) hp
  exact lt_of_mul_lt_mul_left (by linarith only [hδ,hle]) hp'.le

variable {v v' y z : E → Bool}

/-- A decrease in the sum of the margins needs a higher deficit
at some level if the ordinary charge does not increase. -/
theorem margin_pair (hv : Parity g v) (hv' : Parity g v') (hy : Parity g y) (hz : Parity g z)
    (hr : cutState (y ∘ r) = cutState (v ∘ r)) (ht : cutState (z ∘ r) = cutState (v' ∘ r))
    (he : y e ≠ y f) (he' : z e ≠ z f)
    {β : ℝ} (hm : c y + c z + 6 * β < c v + c v' + m v + m v') :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ d, d ∈ P ↔ l < w d) ∧ P.Nonempty ∧
      (∑ b, ((repairRank G (color v b) P : ℝ) + repairRank G (color v' b) P)) + β * P.card <
      (∑ b, ((repairRank G (color y b) P : ℝ) + repairRank G (color z b) P)) := by
  have hy' := hd y
  have hz' := hd z
  rw [if_neg he] at hy'
  rw [if_neg he'] at hz'
  by_contra! hn
  have hle : ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ d, d ∈ P ↔ l < w d) →
      (∑ b, ((repairRank G (color y b) P : ℝ) + repairRank G (color z b) P)) ≤
      (∑ b, ((repairRank G (color v b) P : ℝ) + repairRank G (color v' b) P)) + β * P.card := by
    intro l hl P hp
    by_cases hn' : P.Nonempty
    · exact hn l P hl hp hn'
    rw [not_nonempty_iff_eq_empty.mp hn']
    have hzero (j : E → Bool) (b) : repairRank G (color j b) ∅ = 0 := by
      classical
      by_cases hg : Connected G univ
      · exact (repairRank_eq_zero_iff hg _ _).mpr (by
          rw [compl_empty,union_eq_right.mpr (subset_univ _)]
          exact hg)
      simp [repairRank,hg]
    simp [hzero]
  have hh := (h.pair_levels hv hv' hy hz hr ht β hle).1
  linarith only [hh,hy',hz',hm]

end LevelCharge

#print axioms BalancedTest.comparison_margin
#print axioms LevelCharge.margin_pair
#print axioms LevelCharge.margin_mean
#print axioms LevelCharge.margin_mass
end
end RailBridge.Paired
