import FixedLift.Strict
import FixedLift.Pull

/-!
# A denominator bound for all copies of the cities

A unique optimum controls the error on each edge. Take an edge of weight `1/d`.
If `d` does not divide `k`, each point on the `k`-grid costs `γ/k` or more above the optimum. The same positive constant
works for all finite sets of copies.
-/

namespace FractionalCuts

open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The denominator bound and the row sums give a finite set of vertices. -/
theorem finite_extreme_subtour :
    (Set.extremePoints ℝ {x : V → V → ℝ | SubtourFeasible x}).Finite := by
  let N := (Fintype.card V ^ 2).factorial
  let A := Fin (N + 1) × (V → V → Fin (2 * N + 1))
  let f := fun t : A ↦ fun i j ↦ ((t.2 i j).val : ℝ) / t.1.val
  apply (Set.finite_range f).subset
  intro x hx
  obtain ⟨d,hd,hb,hg⟩ := extreme_subtour_denominator hx
  choose m hm using hg
  have hrow (i : V) : ∑ j, m i j = 2 * d := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, Nat.cast_mul]
    simp_rw [← hm, ← Finset.mul_sum, hx.1.row_sum]
    push_cast
    ring
  have hle (i j : V) : m i j < 2 * N + 1 := by
    have h : m i j ≤ ∑ k, m i k :=
      single_le_sum (f := m i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    rw [hrow] at h
    change d ≤ N at hb
    omega
  refine ⟨(⟨d,Nat.lt_succ_of_le hb⟩,fun i j ↦ ⟨m i j, hle i j⟩), ?_⟩
  funext i j
  change (m i j : ℝ) / d = x i j
  rw [← hm]
  field_simp

end
end FractionalCuts

namespace FundamentalMatch
open Finset FractionalCuts CutObjectives PairMeanCost
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- At a unique optimum, the excess cost controls the error on a specified edge. -/
theorem StrictOptimum.edge_error {c x : V → V → ℝ} (h : StrictOptimum c x) (i j : V) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, SubtourFeasible z →
      |z i j - x i j| ≤ B * (objective c z - objective c x) := by
  let slope := fun y : V → V → ℝ ↦ |y i j - x i j| / (objective c y - objective c x)
  obtain ⟨A,hA⟩ := ((finite_extreme_subtour (V := V)).image slope).bddAbove
  let B := max 1 A
  have hB (y) (hy : y ∈ Set.extremePoints ℝ {u : V → V → ℝ | SubtourFeasible u}) :
      |y i j - x i j| ≤ B * (objective c y - objective c x) := by
    by_cases heq : objective c y = objective c x
    · rw [h.unique y hy.1 heq]
      simp
    have hpos : 0 < objective c y - objective c x :=
      sub_pos.mpr (lt_of_le_of_ne (h.optimum.2 y hy.1) (Ne.symm heq))
    exact (div_le_iff₀ hpos).mp
      ((hA (Set.mem_image_of_mem slope hy)).trans (le_max_right 1 A))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have hcomp (a : ℝ) := extreme_on_support hz
    (fun u v ↦ B * c u v + a * edgeInd i j u v)
  rw [abs_le]
  constructor
  · obtain ⟨y,hy,hle,_⟩ := hcomp 1
    rw [objective_add,objective_add,objective_mul,objective_mul,objective_mul,objective_mul,
      objective_edge_value hy.1.symm,objective_edge_value hz.symm] at hle
    linarith [(abs_le.mp (hB y hy)).1]
  · obtain ⟨y,hy,hle,_⟩ := hcomp (-1)
    rw [objective_add,objective_add,objective_mul,objective_mul,objective_mul,objective_mul,
      objective_edge_value hy.1.symm,objective_edge_value hz.symm] at hle
    linarith [(abs_le.mp (hB y hy)).2]

private theorem grid_distance {d k m : ℕ} (hd : 0 < d) (hbad : ¬ d ∣ k)
    {a : ℝ} (ha : (k : ℝ) * a = m) :
    1 ≤ (d : ℝ) * k * |a - 1 / d| := by
  have hne : k ≠ d * m := fun h ↦ hbad ⟨m,h⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : 1 ≤ |(d : ℝ) * m - k| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : (k : ℝ) + 1 ≤ (d : ℝ) * m := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [le_abs_self ((d : ℝ) * m - k)]
    · have h' : (d : ℝ) * m + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [neg_le_abs ((d : ℝ) * m - k)]
  rw [← abs_of_nonneg (show 0 ≤ (d : ℝ) * k by positivity), ← abs_mul]
  have he : (d : ℝ) * k * (a - 1 / d) = (d : ℝ) * m - k := by
    rw [← ha]
    field_simp
    ring
  rwa [he]

theorem StrictOptimum.triangle {c x : V → V → ℝ} (h : StrictOptimum c x)
    (a b p : V) : c a p ≤ c a b + c b p := by
  by_cases ha : a = b
  · simp [ha,h.diag]
  by_cases hp : b = p
  · simp [hp,h.diag]
  exact (h.strict _ _ _ ha hp).le

/-- An entry of value `1/d` forces a cost increase if `d` does not divide `k`. One constant works for all surjections and all denominators. -/
theorem StrictOptimum.grid_barrier [Nontrivial V]
    {c x : V → V → ℝ} (h : StrictOptimum c x)
    {d : ℕ} (hd : 0 < d) {i j : V} (hv : x i j = 1 / d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (U : Type) [Fintype U] [DecidableEq U] (π : U → V),
      Function.Surjective π → ∀ k : ℕ, 0 < k → ¬ d ∣ k →
      ∀ z : U → U → ℝ, SubtourFeasible z → NatScaled k z →
        objective c x + γ / k ≤ objective (fun u v ↦ c (π u) (π v)) z := by
  obtain ⟨B, hB, he⟩ := h.edge_error i j
  refine ⟨1 / (d * B), by positivity, ?_⟩
  intro U _ _ π hπ k hk hb z hz hzg
  obtain ⟨y, hy, hyg, hle⟩ := exists_fixed_contracted_of_surjective hk hπ hz hzg
  apply le_trans _ (hle c h.symm h.diag h.triangle)
  obtain ⟨m, hm⟩ := hyg i j
  have hbound := grid_distance hd hb hm
  rw [← hv] at hbound
  have h₁ := hbound.trans
    (mul_le_mul_of_nonneg_left (he y hy) (by positivity))
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  linarith

omit [Fintype V] [DecidableEq V] in
/-- The same table accepts each multiple of its denominator. -/
theorem _root_.PairMeanCost.NatScaled.of_dvd {d k : ℕ} {x : V → V → ℝ} (h : NatScaled d x)
    (hdiv : d ∣ k) : NatScaled k x := by
  obtain ⟨m,rfl⟩ := hdiv
  intro u v
  obtain ⟨l,hl⟩ := h u v
  refine ⟨m * l, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← hl]
  ring

/-- A projected metric has a `k`-grid optimum if and only if `d` divides `k`.
The optimum on the copies need not be unique. -/
theorem StrictOptimum.denominators (hn : 3 ≤ Fintype.card V)
    {c x : V → V → ℝ} (h : StrictOptimum c x)
    {d : ℕ} (hd : 0 < d) (hg : NatScaled d x) {i j : V} (hv : x i j = 1 / d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (U : Type) [Fintype U] [DecidableEq U] (π : U → V),
      Function.Surjective π → ∀ k : ℕ, 0 < k →
      let c' := fun u v ↦ c (π u) (π v)
      ((∃ z : U → U → ℝ, IsLPOptimum c' z ∧ NatScaled k z) ↔ d ∣ k) ∧
      (¬ d ∣ k → ∀ z : U → U → ℝ, SubtourFeasible z → NatScaled k z →
        objective c x + γ / k ≤ objective c' z) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨γ, hγ, hlow⟩ := h.grid_barrier hd hv
  refine ⟨γ,hγ,?_⟩
  intro U _ _ π hπ k hk
  obtain ⟨t, ht, htg, htval⟩ :=
    exists_fixed_denominator_pullback hn π hπ h.optimum.1 hd hg
  have heq := htval c h.diag
  have hopt := lp_optimum_of_surjective_lift hπ h.symm h.diag h.triangle h.optimum ht heq
  refine ⟨⟨?_,?_⟩, hlow U π hπ k hk⟩
  · rintro ⟨z, hz, hzg⟩
    by_contra hb
    have h₁ := (hlow U π hπ k hk hb z hz.1 hzg).trans (hz.2 t ht)
    rw [heq] at h₁
    exact not_le_of_gt (lt_add_of_pos_right (objective c x) (by positivity : 0 < γ / k)) h₁
  · exact fun hdiv ↦ ⟨t,hopt,NatScaled.of_dvd htg hdiv⟩

#print axioms finite_extreme_subtour
#print axioms StrictOptimum.edge_error
#print axioms StrictOptimum.grid_barrier
#print axioms StrictOptimum.denominators

end
end FundamentalMatch
