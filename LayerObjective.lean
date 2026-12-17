import LayerPrice

/-!
Each active layer pays for the full set of base arcs.
A unit cost on each clone keeps the distances positive.
-/

namespace DirectedGap
open Finset

variable {V E Ω : Type} [Fintype V] [DecidableEq V]

theorem expected_price (c : V → V → ℝ) (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑ u, ∑ v, c u v * arcMoment R μ d {(u,v)}) = μ (fun s => ∑ u, c u (R s u)) := by
  have h (u v : V) :
      c u v * arcMoment R μ d {(u,v)} = μ (c u v • (fun s => hit (R s) u v)) := by
    rw [μ.map_smul]
    simp [arcMoment,hd,SubtourSquares.pointMoments]
  simp_rw [h,← map_sum]
  apply congr_arg μ
  funext s
  simp [sum_apply,hit]

variable [Fintype E] [DecidableEq E] {L : ℕ} [NeZero L]

omit [Fintype V] [DecidableEq V] in
theorem layer_objective (g : E → V × V) (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hL : 2 ≤ L) (c : V → V → ℝ) (h0 : ∀ v, c v v = 0) (M : ℝ)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (hnorm : μ 1 = 1) {d : ℕ} (hd : 1 ≤ d) :
    (∑ u, ∑ v, DirectedProjection.cost (fun z : E × Fin L => (g z.1).1) c M u v *
      arcMoment (fun S => layered σ π S) μ d {(u,v)}) =
      (M * ∑ e, c (g e).1 (g e).2) * μ (fun S => (S.card:ℝ)) + Fintype.card (E × Fin L) := by
  rw [expected_price _ _ _ hd]
  let a := M * ∑ e, c (g e).1 (g e).2
  let n := (Fintype.card (E × Fin L) : ℝ)
  have h : (fun S : Finset (Fin L) => ∑ u,
      DirectedProjection.cost (fun z : E × Fin L => (g z.1).1) c M u (layered σ π S u)) =
      a • (fun S => (S.card : ℝ)) + n • (1 : Finset (Fin L) → ℝ) := by
    funext S
    rw [layer_cost g σ π hσ hπ hL c h0 M S]
    simp [a,n,mul_comm]
  rw [h,μ.map_add,μ.map_smul,μ.map_smul,hnorm]
  simp [a,n]

#print axioms layer_objective

end DirectedGap
