import DirectedCost
import DirectedMetric

/-!
The unscaled distances are shortest path lengths in the directed network.
A tour expands into an integral circulation on the network.
-/

namespace DirectedGap
open TSPRealTours

/-- A finite nonempty city set has a tour of minimum cost. -/
theorem tour_minimum {V : Type} [Fintype V] [Nonempty V] (c : V → V → ℝ) :
    ∃ a l, IsTour a l ∧ ∀ b q, IsTour b q → pathCost c a l a ≤ pathCost c b q b := by
  classical
  let U : List V := Finset.univ.toList
  let F := U.permutations.toFinset
  let g : List V → ℝ
    | [] => 0
    | a::l => pathCost c a l a
  have hF (l : List V) : l ∈ F ↔ l.Nodup ∧ ∀ v, v ∈ l := by
    have hU : U.Nodup := Finset.nodup_toList _
    rw [show F = U.permutations.toFinset from rfl,List.mem_toFinset,List.mem_permutations]
    constructor
    · intro h
      exact ⟨hU.perm h.symm, fun v => h.mem_iff.mpr (by simp [U])⟩
    · rintro ⟨hn,ha⟩
      exact (List.perm_ext_iff_of_nodup hn hU).2 fun v => by simp [ha v,U]
  have hne : F.Nonempty := ⟨U,(hF U).2 ⟨Finset.nodup_toList _, fun v => by simp [U]⟩⟩
  have hc (a : V) (l : List V) : a::l ∈ F ↔ IsTour a l := by
    rw [hF, List.nodup_cons]
    simp only [IsTour,List.mem_cons]
    tauto
  obtain ⟨_|⟨a,l⟩,hx,hmin⟩ := Finset.exists_min_image F g hne
  · exact (List.not_mem_nil (((hF []).mp hx).2 (Classical.arbitrary V))).elim
  · exact ⟨a,l,(hc a l).mp hx,fun b q h => hmin _ ((hc b q).mpr h)⟩

variable {r : ℕ} [NeZero r]

/-- The metric and an explicit lower bound on all its tours. -/
theorem network_metric (hr : 6 ≤ r) (k : ℕ)
    (hs : ∃ z, Spanning (network r k) z) :
    ∃ c : Vertex r k → Vertex r k → ℝ,
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ u v, ∃ d, route (network r k) (length r k) u v d ∧ c u v = d) ∧
      (∀ u v d, route (network r k) (length r k) u v d → c u v ≤ d) ∧
      (∑ e, c (network r k e).1 (network r k e).2) ≤
        2*((k:ℝ)+2)*(r+1)*(r:ℝ)^(k+1) ∧
      ∀ a l, IsTour a l →
        (2*((k:ℝ)+2)*(r-1)-r)*(r:ℝ)^(k+1) ≤ pathCost c a l a := by
  classical
  obtain ⟨c,h0,h1,htri,he,hex,hmin,hwalk⟩ :=
    metricClosure (network r k) (length r k) (length_pos (by omega) k) hs
  refine ⟨c,h0,h1,htri,hex,hmin,(Finset.sum_le_sum (fun e _ => he e)).trans ?_,?_⟩
  · exact_mod_cast length_sum r k
  · intro a l ht
    obtain ⟨z,hz,hc⟩ := hwalk a l ht
    rw [hc]
    have h := spanning_cost_lower hr k z hz
    have h' : 2*((k:ℝ)+2)*(r-1)*(r:ℝ)^(k+1) ≤
        ((∑ e, length r k e * z e : ℕ) : ℝ) + (r:ℝ)^(k+2) := by
      have hh := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at hh ⊢
      exact hh
    rw [show k+2 = k+1+1 by omega, pow_succ (r:ℝ) (k+1)] at h'
    linarith

omit [NeZero r] in
/-- The ratio of the tour bound to the total cost of the arcs approaches one. -/
theorem price_ratio {k : ℕ} (hr : 6 ≤ r) {α : ℝ}
    (hratio : 4 < (1-α)*(r+1)) (hk : 1 < (1-α)*((k:ℝ)+2)) :
    α * (2*((k:ℝ)+2)*(r+1)*(r:ℝ)^(k+1)) <
      (2*((k:ℝ)+2)*(r-1)-r)*(r:ℝ)^(k+1) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have h₁ := mul_lt_mul_of_pos_left hratio (show 0 < (k:ℝ)+2 by positivity)
  have h₂ := mul_lt_mul_of_pos_right hk (show 0 < (r:ℝ)+1 by positivity)
  linarith

omit [NeZero r] in
theorem ratio_threshold (α : ℝ) (hα : α < 1) :
    ∃ N : ℕ, 6 ≤ N ∧ ∀ r k : ℕ, N ≤ r → N ≤ k →
      4 < (1-α)*((r:ℝ)+1) ∧ 1 < (1-α)*((k:ℝ)+2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(1-α))
  have ht : 4 < (n:ℝ)*(1-α) := (div_lt_iff₀ (by linarith)).mp hn
  refine ⟨max 6 n, le_max_left _ _, fun r k hr hk => ?_⟩
  have hrn : (n:ℝ) ≤ r := by exact_mod_cast (le_max_right 6 n).trans hr
  have hkn : (n:ℝ) ≤ k := by exact_mod_cast (le_max_right 6 n).trans hk
  constructor
  · nlinarith
  · nlinarith

#print axioms tour_minimum
#print axioms network_metric

end DirectedGap
