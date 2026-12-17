import ProjectedOrder
import DirectedExpansion
import DirectedPrice

/-!
# Upper bound on the order for copies of a directed metric

The base metric and the required factor give a constant.
An order suffices if its square is no smaller than this constant times the number of copies.
The constant is independent of the multiplicities and the price scale.
-/

namespace DirectedGap
open Finset TSPRealTours DirectedExpansion

private theorem filter_budget {τ : ℝ} (ht : 1 < τ) {H : ℕ} (hh : 1 ≤ H) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n r : ℕ, 1 ≤ n → K*n ≤ r^2 →
      ∃ m : ℕ, H*(m+2)+1 ≤ r ∧
        τ * (H:ℝ) * n ≤ (τ-1)*(2*(m:ℝ)+1)^2 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (τ * H * (3*(H:ℝ))^2 / (τ-1))
  let K := max B ((3*H)^2)
  have hk : (3*H)^2 ≤ K := le_max_right _ _
  have hu : τ * H * (3*(H:ℝ))^2 ≤ (τ-1)*K := by
    rw [mul_comm (τ-1)]
    exact (div_le_iff₀ (by linarith)).mp
      (hB.le.trans (Nat.cast_le.mpr (le_max_left _ _)))
  refine ⟨K, (one_le_pow₀ (show 1 ≤ 3*H by omega)).trans hk,?_⟩
  intro n r hn hr
  have hlarge : 3*H ≤ r :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hk.trans ((Nat.le_mul_of_pos_right K hn).trans hr))
  let m := (r-1)/H - 2
  have hq : 2 ≤ (r-1)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have he : m+2 = (r-1)/H := Nat.sub_add_cancel hq
  refine ⟨m,by rw [he]; have := Nat.mul_div_le (r-1) H; omega,?_⟩
  have hcap : r ≤ 3*H*(2*m+1) := by
    have hu' := Nat.lt_mul_div_succ (r-1) hh
    rw [← he] at hu'
    have hlow : r ≤ H*(m+2+1) := by omega
    nlinarith only [hlow,Nat.zero_le (H*m)]
  have hr' : (K:ℝ)*n ≤ (3*(H:ℝ))^2 * (2*(m:ℝ)+1)^2 := by
    rw [← mul_pow]
    exact_mod_cast hr.trans (Nat.pow_le_pow_left hcap 2)
  have ht' : 0 < (H:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (show 0 < (3*(H:ℝ))^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hr' (by linarith : 0 ≤ τ-1)]

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype V] [DecidableEq V] in
private theorem clone_objective {r : ℕ} {y : Finset (W × W) → ℝ}
    (hy : DirectedSOS r y) (p : W → V) (c : V → V → ℝ) (M : ℝ) :
    (∑ u, ∑ v, DirectedProjection.cost p c M u v * y {(u,v)}) =
      M * (∑ u, ∑ v, c (p u) (p v) * y {(u,v)}) + Fintype.card W := by
  have h (u v : W) : DirectedProjection.cost p c M u v * y {(u,v)} =
      M * (c (p u) (p v) * y {(u,v)}) + y {(u,v)} := by
    unfold DirectedProjection.cost
    by_cases h : u = v
    · subst v
      rw [show y {(u,u)} = 0 from (hy.degree ∅ (by simp) u).1]
      ring
    rw [if_neg h]
    ring
  have hd (u : W) : (∑ v, y {(u,v)}) = 1 := (hy.degree ∅ (by simp) u).2.1.trans hy.normalized
  simp only [h,sum_add_distrib,hd,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]

/-- A single base metric has one order bound for all copy counts and positive scales. -/
theorem clone_order [Nontrivial V] (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ : ℝ} (ht : 1 < τ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] [Nontrivial W]
      (p : W → V), Function.Surjective p → ∀ M : ℝ, 0 < M →
      let b := DirectedProjection.cost p c M
      ∃ u z, IsTour u z ∧ (∀ a l, IsTour a l → pathCost b u z u ≤ pathCost b a l a) ∧
        ∀ r : ℕ, K * Fintype.card W ≤ r^2 →
          ∀ y, DirectedSOS r y →
            pathCost b u z u ≤ τ * ∑ i, ∑ j, b i j * y {(i,j)} := by
  obtain ⟨a,l,ha,hopt⟩ := tour_minimum c
  let C := pathCost c a l a
  have hc (u v : V) : 0 ≤ c u v := by
    obtain h|h := eq_or_ne u v
    · rw [h,h0]
    exact zero_le_one.trans (h1 _ _ h)
  have hC : 0 ≤ C := by
    unfold C
    rw [RankObstruction.pathCost_eq_sum_arcs]
    exact List.sum_nonneg (fun _ he => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      exact hc _ _)
  obtain ⟨H,hH⟩ := exists_nat_gt (C+1)
  have hh : 1 ≤ H := by exact_mod_cast (by linarith : (1:ℝ) ≤ H)
  obtain ⟨K,hK,hfilter⟩ := filter_budget ht hh
  refine ⟨K,hK,?_⟩
  intro W _ _ _ p hp M hM b
  let n := Fintype.card W
  let u := cloneRoot p hp a
  let z := cloneTail p hp a l
  have he : pathCost b u z u = M*C+n := cloneTour_cost p hp c h0 M ha
  refine ⟨u,z,cloneTour_isTour p hp ha,?_,?_⟩
  · intro v t hv
    rw [he]
    exact DirectedProjection.tour_lower p hp c htri M C hM hopt hv
  intro r hr y hy
  obtain ⟨m,hm,hbudget⟩ := hfilter n r Fintype.card_pos hr
  obtain _|R := r
  · omega
  have ho := projected_order hy p hp c h0 h1 htri C hC hopt H m (by linarith) (by omega)
  let F := ∑ i, ∑ j, c (p i) (p j) * y {(i,j)}
  have hfactor : τ * ((H:ℝ) * (C*n / (2*(m:ℝ)+1)^2)) ≤ (τ-1)*C := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hbudget hC]
  have hlower : C ≤ τ * F := by
    change C ≤ F + (H:ℝ) * (C*n / (2*(m:ℝ)+1)^2) at ho
    linarith only [hfactor,mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ τ)]
  rw [he,clone_objective hy p c M]
  change M*C+n ≤ τ * (M*F+n)
  linarith only [mul_le_mul_of_nonneg_left hlower hM.le,
    mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms clone_order

end DirectedGap
