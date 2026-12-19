import WalkBudgetTours
import TightPooled

/-!
# Metric tours from mean cut bounds

Use a finite distribution on connected even multigraphs within the support of an optimum.
The test limits only the mean on tight cuts. For singleton cuts, it uses ordinary vertex degrees.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours RailBridge

/-- A mean of at most eight thirds on each tight cut suffices for the tour bound. -/
theorem tour_of_mean_cuts {V Ω : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype Ω] (r : V) {x c : V → V → ℝ} (hx : SubtourFeasible x)
    (hc : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ z, SubtourFeasible z → objective c x ≤ objective c z)
    (μ : Ω → ℝ) (hm : ∀ w, 0 ≤ μ w) (ht : ∑ w, μ w = 1)
    (H : Ω → V → V → ℕ)
    (hs : ∀ w u v, H w u v = H w v u)
    (hsupp : ∀ w u v, x u v = 0 → H w u v = 0)
    (he : ∀ w f, PathSubtour.Nonconstant f → 2 ≤ railCut (H w) f ∧ Even (railCut (H w) f))
    (hcut : ∀ S, IsTightCut x S →
      cutWeight (fun u v => ∑ w, μ w * (H w u v : ℝ)) S ≤ 2 * (4 / 3 : ℝ)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  let y : V → V → ℝ := fun u v => ∑ w, μ w * (H w u v : ℝ)
  have hysymm : ∀ i j, y i j = y j i := fun i j =>
    sum_congr rfl fun w _ => by rw [hs w i j]
  have hysupp : ∀ i j, x i j = 0 → y i j = 0 := fun i j hx0 =>
    sum_eq_zero fun w _ => by rw [hsupp w i j hx0]; simp
  have hobj := PooledRounding.objective_le_metric_of_tight_cuts hx hc htri hmin hysymm hysupp
    (fun S he hu hw => hcut S ⟨he, hu, hw⟩)
  let f : Ω → ℝ := fun w => (1 / 2 : ℝ) * ∑ u, ∑ v, (H w u v : ℝ) * c u v
  obtain ⟨w₀, hw₀⟩ := AverageRepair.exists_le_weighted_average hm ht (f := f)
  have havg : (∑ w, μ w * f w) = objective c y := by
    unfold objective
    dsimp only [f, y]
    calc
      (∑ w, μ w * ((1 / 2 : ℝ) * ∑ u, ∑ v, (H w u v : ℝ) * c u v))
          = (1 / 2 : ℝ) * ∑ w, ∑ u, ∑ v, c u v * (μ w * (H w u v : ℝ)) := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = (1 / 2 : ℝ) * ∑ u, ∑ v, ∑ w, c u v * (μ w * (H w u v : ℝ)) := by
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
      _ = (1 / 2 : ℝ) * ∑ u, ∑ v, c u v * ∑ w, μ w * (H w u v : ℝ) := by
        congr 1
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => (mul_sum _ _ _).symm
  obtain ⟨l, hl, htour⟩ := table_tour r (H w₀) (hs w₀) (he w₀)
  exact ⟨l, hl, (htour c hc hz htri).trans (hw₀.trans (havg.le.trans hobj))⟩

/-- At an optimum with only singleton tight cuts, use vertex degrees in place of edge bounds. -/
theorem tour_of_vertex_degrees {V Ω : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype Ω] (r : V) {x c : V → V → ℝ} (hx : SubtourFeasible x)
    (hc : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ z, SubtourFeasible z → objective c x ≤ objective c z)
    (htight : ∀ S, IsTightCut x S → S.card = 1 ∨ (Sᶜ).card = 1)
    (μ : Ω → ℝ) (hm : ∀ w, 0 ≤ μ w) (ht : ∑ w, μ w = 1)
    (H : Ω → V → V → ℕ)
    (hs : ∀ w u v, H w u v = H w v u)
    (hsupp : ∀ w u v, x u v = 0 → H w u v = 0)
    (he : ∀ w f, PathSubtour.Nonconstant f → 2 ≤ railCut (H w) f ∧ Even (railCut (H w) f))
    (hdeg : ∀ i, (∑ w, μ w * ∑ j, (H w i j : ℝ)) ≤ 8 / 3) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  let y : V → V → ℝ := fun u v => ∑ w, μ w * (H w u v : ℝ)
  have hysupp : ∀ i j, x i j = 0 → y i j = 0 := fun i j hx0 =>
    sum_eq_zero fun w _ => by rw [hsupp w i j hx0]; simp
  refine tour_of_mean_cuts r hx hc hz htri hmin μ hm ht H hs hsupp he ?_
  have hsing : ∀ i, cutWeight y {i} ≤ 2 * (4 / 3 : ℝ) := by
    intro i
    have hdiag : y i i = 0 := hysupp i i (hx.diag_zero i)
    have hrow : cutWeight y {i} = ∑ j, y i j := by
      unfold cutWeight crossWeight
      rw [sum_singleton]
      have hsplit := sum_add_sum_compl ({i} : Finset V) (fun j => y i j)
      rw [sum_singleton, hdiag, zero_add] at hsplit
      exact hsplit
    rw [hrow]
    have hswap : (∑ j, y i j) = ∑ w, μ w * ∑ j, (H w i j : ℝ) := by
      dsimp only [y]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => (mul_sum _ _ _).symm
    rw [hswap]
    linarith [hdeg i]
  intro A hA
  rcases htight A hA with hcard | hcard
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
    exact hsing i
  · obtain ⟨i, hi⟩ := card_eq_one.mp hcard
    have hysymm : ∀ i j, y i j = y j i := fun i j =>
      sum_congr rfl fun w _ => by rw [hs w i j]
    rw [← cutWeight_compl hysymm A, hi]
    exact hsing i

/-- Equal weights permit an integer test on the total number of crossings. -/
theorem tour_of_tight_walks {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (h : ∃ q : ℕ, 0 < q ∧ ∃ H : Fin (3*q) → V → V → ℕ,
      (∀ i u v, H i u v = H i v u) ∧
      (∀ i u v, x u v = 0 → H i u v = 0) ∧
      (∀ i f, PathSubtour.Nonconstant f →
        2 ≤ railCut (H i) f ∧ Even (railCut (H i) f)) ∧
      ∀ S, IsTightCut x S → (∑ i, railCut (H i) (fun u => decide (u ∈ S))) ≤ 8*q) :
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∀ z, SubtourFeasible z → objective c x ≤ objective c z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨q, hq, H, hs, hsupp, he, htight⟩ := h
  intro c hc hz _ htri hmin
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let μ : Fin (3 * q) → ℝ := fun _ => (1 : ℝ) / (3 * (q : ℝ))
  have hm : ∀ i, 0 ≤ μ i := fun _ => by positivity
  have ht : ∑ i, μ i = 1 := by
    simp only [μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp
  let y : V → V → ℝ := fun u v => ∑ i, μ i * (H i u v : ℝ)
  refine tour_of_mean_cuts r hx hc hz htri hmin μ hm ht H hs hsupp he ?_
  intro S hS'
  have hS : univ.filter (fun u => decide (u ∈ S) = true) = S := by ext u; simp
  have hSc : univ.filter (fun v => decide (v ∈ S) = false) = Sᶜ := by ext v; simp
  have hcut : cutWeight y S =
      (1 / (3 * (q : ℝ))) * ((∑ i, railCut (H i) (fun u => decide (u ∈ S)) : ℕ) : ℝ) := by
    unfold cutWeight crossWeight railCut
    simp_rw [hS, hSc, Nat.cast_sum, mul_sum]
    dsimp only [y, μ]
    calc
      (∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ i, 1 / (3 * (q : ℝ)) * (H i u v : ℝ))
          = ∑ u ∈ S, ∑ i, ∑ v ∈ Sᶜ, 1 / (3 * (q : ℝ)) * (H i u v : ℝ) :=
        sum_congr rfl fun u _ => sum_comm
      _ = ∑ i, ∑ u ∈ S, ∑ v ∈ Sᶜ, 1 / (3 * (q : ℝ)) * (H i u v : ℝ) := sum_comm
  have hle : ((∑ i, railCut (H i) (fun u => decide (u ∈ S)) : ℕ) : ℝ) ≤ 8 * (q : ℝ) := by
    exact_mod_cast htight S hS'
  change cutWeight y S ≤ _
  rw [hcut]
  calc
    (1 / (3 * (q : ℝ))) * ((∑ i, railCut (H i) (fun u => decide (u ∈ S)) : ℕ) : ℝ)
        ≤ (1 / (3 * (q : ℝ))) * (8 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (4 / 3 : ℝ) := by field_simp; ring

#print axioms tour_of_mean_cuts
#print axioms tour_of_vertex_degrees
#print axioms tour_of_tight_walks

end RailBridge.Subdivision
