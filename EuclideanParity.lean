import ShortVectors
import LinearParity
import VariableDegree

/-!
# A Euclidean hierarchy gap

Short integer coordinates keep the parity edges and the tour cost separation.
-/

namespace XorTour

open Finset StandardSA TSPRealTours TripleMetric SparseEmbedding

noncomputable section

private theorem euclidean_edge_lower {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) {d : ℕ} (z : City V → Fin d → ℤ)
    (hB : 0 < vectorScale d)
    (hz : ∀ u v, u ≠ v →
      (1 - 1 / 10 ^ 9) * vectorScale d ≤ integerDistance z u v ∧
      ((graph A).Adj u v →
        integerDistance z u v ≤ (1 + 1 / 10 ^ 9) * vectorScale d) ∧
      (¬ (graph A).Adj u v → (11 / 10 : ℝ) * vectorScale d ≤ integerDistance z u v))
    {u v : City V} (huv : u ≠ v) :
    vectorScale d * (1 - 1 / 10 ^ 9) +
        vectorScale d / 10 * (cost A u v - 1) ≤ integerDistance z u v := by
  by_cases hu : unit A u v
  · have h := (hz u v huv).1
    rw [(cost_eq_one_iff A).mpr ⟨huv, hu⟩]
    nlinarith
  · have h := (hz u v huv).2.2 hu
    rw [(cost_eq_two_iff A).mpr ⟨huv, hu⟩]
    nlinarith

private theorem one_le_integerDistance {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 1 ≤ d) (z : V → Fin d → ℤ)
    (hz : ∀ u v, u ≠ v →
      (1 - 1 / 10 ^ 9) * vectorScale d ≤ integerDistance z u v)
    {u v : V} (huv : u ≠ v) : 1 ≤ integerDistance z u v := by
  have hB0 : 0 ≤ vectorScale d := Real.sqrt_nonneg _
  have hBsq : vectorScale d ^ 2 = 8 * (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : 2 ≤ vectorScale d := by nlinarith
  have h := hz u v huv
  nlinarith

/-- The parity graph has an integer Euclidean cost separation at each specified hierarchy level. -/
theorem euclidean_gap {n d : ℕ} [NeZero n] [LinearOrder (City (Node n))]
    (hd : 1 ≤ d) (hsize : 2 ^ 65 * (8 * (15 * d)) ≤ n) :
    let N := 10443 * n
    ∃ (k : ℕ) (z : City (Node n) → Fin k → ℤ) (F : ℝ),
      1 ≤ k ∧
      (k : ℝ) ≤ 10 ^ 26 * (1 + Real.log (N + 5)) ∧
      (∀ v j, |z v j| ≤ 5) ∧ Function.Injective z ∧
      0 < F ∧
      (∀ a l, IsTour a l →
        (1 + 1 / 4000000) * F ≤ pathCost (integerDistance z) a l a) ∧
      (∀ r, 1 ≤ r → r ≤ d →
        ∃ y : Finset (Edge (City (Node n))) → ℝ,
          StandardSOS.Feasible r y ∧
          0 < objective (integerDistance z) (projection y) ∧
          objective (integerDistance z) (projection y) ≤ F) ∧
      ∀ t, t ≤ d - 1 →
        ∃ y : Finset (Edge (City (Node n))) → ℝ,
          Feasible t y ∧ 0 < objective (integerDistance z) (projection y) ∧
          objective (integerDistance z) (projection y) ≤ F := by
  intro N
  classical
  obtain ⟨P, b, hweight, hmin, _hg, hsol⟩ := support_gap hd hsize
  let A := Arc P b
  let G := graph A
  have hdegree (x : City (Node n)) : G.degree x ≤ 5 := by
    have hx := variable_graph_degree P b x
    unfold SimpleGraph.degree SimpleGraph.neighborFinset at hx ⊢
    rw [Set.toFinset_card] at hx ⊢
    have heq := @Fintype.card_congr _ _ (G.neighborSetFintype x)
      (variableNeighborFintype P b x) (Equiv.refl _)
    omega
  obtain ⟨k, z, hk, hkdim, hzshort, hzinj, hB, hdist⟩ :=
    exists_short_vectors G hdegree
  let B := vectorScale k
  let F : ℝ := (1 + 1 / 10 ^ 9) * B * N
  have hN : N = Fintype.card (City (Node n)) := by
    dsimp [N]
    exact (city_card n).symm
  have hNpos : (0 : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 10443) (NeZero.pos n)
  have hF : 0 < F := by
    dsimp [F, B]
    positivity
  have hcOne (u v : City (Node n)) (huv : u ≠ v) :
      1 ≤ integerDistance z u v :=
    one_le_integerDistance hk z (fun x y hxy ↦ (hdist x y hxy).1) huv
  have hsos : ∀ r, 1 ≤ r → r ≤ d →
      ∃ y : Finset (Edge (City (Node n))) → ℝ,
        StandardSOS.Feasible r y ∧
        0 < objective (integerDistance z) (projection y) ∧
        objective (integerDistance z) (projection y) ≤ F := by
    intro r hr hrd
    obtain ⟨y, hy, hyzero⟩ := hsol r hr hrd
    have hprice : objective (integerDistance z) (projection y) ≤ F := by
      have he : ∀ e : Edge (City (Node n)), y {e} ≠ 0 →
          integerDistance z e.1.1 e.1.2 ≤ (1 + 1 / 10 ^ 9) * B := by
        intro e he
        have hu : unit A e.1.1 e.1.2 :=
          Classical.byContradiction fun hnu ↦ he (hyzero e hnu)
        exact (hdist e.1.1 e.1.2 (ne_of_lt e.2)).2.1 hu
      have hp := GraphHierarchy.price_le hr hy (integerDistance z)
        (integerDistance_symm z) ((1 + 1 / 10 ^ 9) * B) he
      simpa [F, hN] using hp
    obtain ⟨ysa, hysa, hproj⟩ := StandardSOS.exists_sa hr hy
    have hpositive : 0 < objective (integerDistance z) (projection y) := by
      have hlo := GraphHierarchy.lower (integerDistance z) hcOne hysa
      rw [hproj] at hlo
      rw [← hN] at hlo
      linarith
    exact ⟨y, hy, hpositive, hprice⟩
  have hsa : ∀ t, t ≤ d - 1 →
      ∃ y : Finset (Edge (City (Node n))) → ℝ,
        Feasible t y ∧ 0 < objective (integerDistance z) (projection y) ∧
        objective (integerDistance z) (projection y) ≤ F := by
    intro t ht
    obtain ⟨y, hy, hypos, hyF⟩ := hsos (t + 1) (by omega) (by omega)
    obtain ⟨w, hw, hp⟩ := StandardSOS.exists_sa (by omega : 1 ≤ t + 1) hy
    exact ⟨w, hw, by rw [hp]; exact hypos, by rw [hp]; exact hyF⟩
  refine ⟨k, z, F, hk, ?_, hzshort, hzinj, hF, ?_, hsos, hsa⟩
  · rw [hN]
    exact hkdim
  intro a l ht
  obtain ⟨σ, R, hpath, hfix, _hreg⟩ :=
    tour_support A (arc_loopless P b) node_size ht
  have hpoint (x : City (Node n)) :
      B * (1 - 1 / 10 ^ 9) + B / 10 * (cost A x (σ x) - 1) ≤
        integerDistance z x (σ x) :=
    euclidean_edge_lower A z hB hdist (hfix x)
  have hlower :
      B * (1 - 1 / 10 ^ 9) * N +
          B / 10 * (pathCost (cost A) a l a - N) ≤
        pathCost (integerDistance z) a l a := by
    have hsecond : (∑ x, B / 10 * (cost A x (σ x) - 1)) =
        B / 10 * ((∑ x, cost A x (σ x)) - Fintype.card (City (Node n))) := by
      calc
        ∑ x, B / 10 * (cost A x (σ x) - 1) =
            ∑ x, (B / 10 * cost A x (σ x) - B / 10) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = (∑ x, B / 10 * cost A x (σ x)) - ∑ _x : City (Node n), B / 10 :=
          sum_sub_distrib
        _ = B / 10 * (∑ x, cost A x (σ x)) -
            B / 10 * Fintype.card (City (Node n)) := by
          rw [mul_sum]
          simp
          ring
        _ = B / 10 * ((∑ x, cost A x (σ x)) -
            Fintype.card (City (Node n))) := by ring
    have hexpand :
        (∑ x, (B * (1 - 1 / 10 ^ 9) + B / 10 * (cost A x (σ x) - 1))) =
          B * (1 - 1 / 10 ^ 9) * Fintype.card (City (Node n)) +
            B / 10 * ((∑ x, cost A x (σ x)) - Fintype.card (City (Node n))) := by
      rw [sum_add_distrib, hsecond]
      simp
      ring
    calc
      B * (1 - 1 / 10 ^ 9) * N + B / 10 * (pathCost (cost A) a l a - N) =
          ∑ x, (B * (1 - 1 / 10 ^ 9) + B / 10 * (cost A x (σ x) - 1)) := by
        rw [hpath, hexpand, hN]
      _ ≤ ∑ x, integerDistance z x (σ x) := sum_le_sum fun x _ ↦ hpoint x
      _ = pathCost (integerDistance z) a l a := (hpath _).symm
  have hpenalty := tour_penalty (fun ω ↦ hweight.trans (hmin ω)) ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  dsimp only [F]
  rw [city_card] at hpenalty
  dsimp only [N] at hlower ⊢
  push_cast at hpenalty hlower ⊢
  nlinarith

#print axioms euclidean_gap

end

end XorTour
