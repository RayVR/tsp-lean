import LayerSystems
import AmplificationPrice
import DirectedStrength

/-!
A fixed Eulerian multigraph gives one family of enlarged cost tables.
The number of layers determines the two relaxation orders.
The constants of the family are independent of these orders.
-/

namespace DirectedGap
open TSPRealTours

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- A fractional tour gap in a multigraph persists on arbitrarily large tables. -/
theorem amplification [Nontrivial V] [Nonempty E] {ρ X C : ℝ} {D : ℕ}
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hopt : ∀ a l, IsTour a l → C ≤ pathCost c a l a)
    (g : E → V × V) (hs : Spanning g (fun _ => 1)) (hD : 2 ≤ D)
    (hc : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      (D:ℝ) ≤ ∑ e, if f (g e).1 = true ∧ f (g e).2 = false then (1:ℝ) else 0)
    (hsum : (∑ e, c (g e).1 (g e).2) ≤ D * X)
    (hρ : 0 ≤ ρ) (hX : 0 ≤ X) (hgap : ρ * X < C) :
    ∃ (B A : ℕ) (σ π : Equiv.Perm E), 8 ≤ B ∧ 1 ≤ A ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      let p := fun u : E × Fin L => (g u.1).1
      let b := DirectedProjection.cost p c ((A:ℝ) * Fintype.card (E × Fin L))
      (∀ u, b u u = 0) ∧
      (∀ u v, u ≠ v → 1 ≤ b u v) ∧
      (∀ u v w, b u w ≤ b u v + b v w) ∧
      ∀ t d, B*t ≤ L → 1+B*d^2 ≤ L →
        ∃ (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (F : ℝ),
          μ 1 = 1 ∧ (∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) ∧
          DirectedSA t (arcMoment (fun S => layered σ π S) μ (t+1)) ∧
          DirectedSOS (d+1) (arcMoment (fun S => layered σ π S) μ (2*(d+1))) ∧
          0 < F ∧
          (∀ j : ℕ, 1 ≤ j →
            (∑ u, ∑ v, b u v * arcMoment (fun S => layered σ π S) μ j {(u,v)}) = F) ∧
          ∀ a l, IsTour a l → ρ * F < pathCost b a l a := by
  obtain ⟨σ,π,hσ,hπ,hfib,hconn⟩ := rotations g hs
  obtain ⟨B,A,hB,hpow,hA,hprice⟩ := price_constants π hgap
  have hsurj := tail_surjective (g := g) (show 1 ≤ D by omega) hc
  refine ⟨B,A,σ,π,hB,hA,?_⟩
  intro L _ hL
  letI : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let p := fun u : E × Fin L => (g u.1).1
  let n : ℝ := Fintype.card (E × Fin L)
  let M := (A:ℝ)*n
  have hn : 0 < n := by unfold n; positivity
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hM := mul_pos hA' hn
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨e,he⟩ := hsurj v
    exact ⟨(e,0),he⟩
  refine ⟨DirectedProjection.cost_self p c M h0,
    fun _ _ h => DirectedProjection.one_le_cost p c hM h0 h1 h,
    DirectedProjection.cost_triangle p c hM h0 h1 htri,?_⟩
  intro t d ht hd
  obtain ⟨μ,hμ,hpos,hmean,hsa,hsos⟩ :=
    joint_lift (L := L) g hsurj hc σ π hσ hπ hfib hconn hpow hD hB (by omega) ht hd
  let total := ∑ e, c (g e).1 (g e).2
  let q := μ (fun S => (S.card:ℝ))
  have hq : 0 ≤ q := hpos _ (fun _ => by positivity)
  have htotal : 0 ≤ total := by
    refine Finset.sum_nonneg fun e _ => ?_
    rcases eq_or_ne (g e).1 (g e).2 with he|he
    · simp [he,h0]
    · exact zero_le_one.trans (h1 _ _ he)
  refine ⟨μ, M * total * q + n, hμ, hpos, hsa, hsos,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hM.le htotal) hq) hn,
    fun j hj => layer_objective g σ π hσ hπ (by omega) c h0 M μ hμ hj,?_⟩
  intro a l htour
  have ht := expected_scale hρ hX hq hn hM rfl hprice hsum hmean
  exact ht.trans_le (DirectedProjection.tour_lower p hp c htri M C hM hopt htour)

#print axioms amplification

end DirectedGap
