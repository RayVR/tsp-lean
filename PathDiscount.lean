import FourCityPaths
import EndCycle

/-!
# A cost saving for four-city paths

Choose the first matching with mean x/2. Conditional on each matching,
both ends of each pair have the same chance of selection.
-/

namespace PathMinimum

open Finset FractionalCuts TSPRealTours CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {k : ℕ}

private theorem fixed_matching (hcard : Fintype.card V = 4 * k) (hk : 0 < k)
    (hx : SubtourFeasible x) {A : V → V → ℝ} (hA : OddMatching.Atom A) :
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (P : J → List (List V)),
      (∀ j, 0 < q j) ∧ (∑ j, q j = 1) ∧ (∀ j, Partition (P j) k 4) ∧
      (∀ v, (∑ j, q j * ((ends (P j)).count v : ℝ)) = 1/2) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        ∑ j, q j * ((P j).map (listCost c)).sum ≤
          objective c x / 2 + objective (fun u v => c u v * (1 - x u v / 2)) A / 2 := by
  choose m hmate huniq using hA.exists_mate
  have hn (v : V) : m v ≠ v := by
    intro h
    have he := hmate v
    rw [h,hA.diag] at he
    norm_num at he
  have hm : Function.Involutive m := fun v =>
    (huniq (m v) v ((hA.symm (m v) v).trans (hmate v))).symm
  have hl (v : V) : x v (m v) ≤ 2 * (1/2) := by
    simpa using HalfCuts.subtour_edge_le_one (by omega) hx (hn v).symm
  obtain ⟨J,hJ,q,P,hq,h1,hP,he,hc⟩ :=
    law_of_pairs (a := fun _ => 1/2) hcard hx hm hn (by intro v; norm_num) hl
  refine ⟨J,hJ,q,P,hq,h1,hP,he,fun c cs cd ct => ?_⟩
  have hval (f : V → V → ℝ) : objective f A = ∑ u, f u (m u) := by
    have hzero (u v : V) (h : v ≠ m u) : A u v = 0 :=
      (hA.entries u v).resolve_right fun h2 => h (huniq u v h2)
    have hs (u : V) : (∑ v, f u v * A u v) = f u (m u) * 2 := by
      rw [sum_eq_single_of_mem (m u) (mem_univ _) fun v _ hv => by simp [hzero u v hv],hmate]
    simp only [objective,hs,← sum_mul]
    ring
  rw [hval]
  exact hc c cs cd ct

omit [DecidableEq V] in
private theorem price_identity (c x : V → V → ℝ) :
    objective c x / 2 + objective (fun u v => c u v * (1 - x u v / 2)) x / 2 =
      objective (fun u v => c u v * (1 - x u v / 4)) x := by
  have he : (fun u v => c u v * (1 - x u v / 4)) =
      fun u v => (1/2) * c u v + (1/2) * (c u v * (1 - x u v / 2)) := by
    funext u v
    ring
  rw [he,objective_add,objective_mul,objective_mul]
  ring

/-- For every subtour point, a single distribution of disjoint paths
saves a quarter of the squared edge weights at all metric prices.
Every city is an endpoint with probability one half. -/
theorem four_paths (hcard : Fintype.card V = 4 * k) (hk : 0 < k) (hx : SubtourFeasible x) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (P : I → List (List V)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Partition (P i) k 4) ∧
      (∀ v, (∑ i, p i * ((ends (P i)).count v : ℝ)) = 1/2) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        ∑ i, p i * ((P i).map (listCost c)).sum ≤
          objective (fun u v => c u v * (1 - x u v / 4)) x := by
  have hev : Even (Fintype.card V) := ⟨2 * k,by omega⟩
  obtain ⟨I,hI,p,A,hp,h1,hA,hmix⟩ := (OddMatching.of_subtour hx hev).mixture
  choose J hJ q P hq hsum hP he hc using fun i => fixed_matching hcard hk hx (hA i)
  letI (i : I) : Fintype (J i) := hJ i
  refine ⟨Σ i, J i,inferInstance,fun ij => p ij.1 * q ij.1 ij.2,fun ij => P ij.1 ij.2,
    fun ij => mul_nonneg (hp _) (hq _ _).le,?_,fun ij => hP _ _,?_,?_⟩
  · rw [Fintype.sum_sigma]
    simp_rw [← mul_sum,hsum,mul_one,h1]
  · intro v
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc,← mul_sum,he,← sum_mul,h1,one_mul]
  intro c cs cd ct
  rw [Fintype.sum_sigma,← price_identity]
  simp only [mul_assoc,← mul_sum]
  apply (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hc i c cs cd ct) (hp i)).trans
  simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul,← mul_div_assoc,← sum_div,
    objective_of_mixture hmix]
  exact le_rfl

omit [DecidableEq V] in
/-- A lower bound on each positive edge turns the saving into a fixed factor. -/
theorem discount_bound (c : V → V → ℝ) (cn : ∀ u v, 0 ≤ c u v) {b : ℝ}
    (hb : 0 ≤ b) (hl : ∀ u v, x u v = 0 ∨ b ≤ x u v) :
    objective (fun u v => c u v * (1 - x u v / 4)) x ≤
      (1 - b / 4) * objective c x := by
  rw [← objective_mul]
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rcases hl u v with h|h
  · simp [h]
  dsimp only
  rw [mul_comm (c u v)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (cn u v)) (hb.trans h)

/-- At denominator d the same law costs at most 1 − 1/(4d) times the objective.
The half-integral bound is seven eighths. -/
theorem four_paths_fixed (hcard : Fintype.card V = 4 * k) (hk : 0 < k)
    (hx : SubtourFeasible x) {d : ℕ} (hd : 0 < d)
    (hint : ∀ u v, ∃ j : ℕ, (d : ℝ) * x u v = (j : ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (P : I → List (List V)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Partition (P i) k 4) ∧
      (∀ v, (∑ i, p i * ((ends (P i)).count v : ℝ)) = 1/2) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        ∑ i, p i * ((P i).map (listCost c)).sum ≤ (1 - 1 / (4 * (d : ℝ))) * objective c x := by
  obtain ⟨I,hI,p,P,hp,h1,hP,he,hc⟩ := four_paths hcard hk hx
  refine ⟨I,hI,p,P,hp,h1,hP,he,fun c cs cd ct => (hc c cs cd ct).trans ?_⟩
  have cn (u v) : 0 ≤ c u v := by linarith [ct u v u,cs v u,cd u]
  have hr : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [show 1 / (4 * (d : ℝ)) = 1 / (d : ℝ) / 4 by field_simp; ring]
  apply discount_bound c cn (by positivity)
  intro u v
  obtain ⟨j,hj⟩ := hint u v
  by_cases h : j = 0
  · left
    simp [h,hr.ne'] at hj
    exact hj
  right
  rw [div_le_iff₀ hr,mul_comm, hj]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

#print axioms four_paths_fixed

#print axioms four_paths

end PathMinimum
