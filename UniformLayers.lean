import LayerAmplification
import DirectedRound
import DirectedPrice

/-!
The balanced LP point can have arbitrary real entries.
A finite circulation and a scale factor suffice for all larger numbers of layers.
The same table and the same moments work for the two directed systems.
-/

namespace DirectedGap
open TSPRealTours

/-- A strict gap in the balanced relaxation gives a gap in standard directed tour relaxations. -/
theorem copy_family {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (x : V → V → ℝ) (hx : ATbal 1 x)
    (hgap : ∀ a l, IsTour a l → ρ * (∑ u, ∑ v, c u v * x u v) < pathCost c a l a) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (s : E → V) (B A : ℕ) (σ π : Equiv.Perm E), Function.Surjective s ∧ 8 ≤ B ∧ 1 ≤ A ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      let p := fun u : E × Fin L => s u.1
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
  classical
  let X := ∑ u, ∑ v, c u v * x u v
  obtain ⟨a,l,ht,hopt⟩ := tour_minimum c
  let C := pathCost c a l a
  have hc : ∀ u v, 0 ≤ c u v := by
    intro u v
    obtain h|h := eq_or_ne u v
    · simp [h,h0]
    exact zero_le_one.trans (h1 u v h)
  have hX : 0 ≤ X := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hc u v) (hx.box u v).1
  have hg : ρ * X < C := hgap a l ht
  let ε := (C - ρ * X)/(ρ+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hg) (by positivity)
  have he : ρ * (X + ε) < C := by
    have hid : ε * (ρ+1) = C - ρ * X := div_mul_cancel₀ _ (by positivity)
    linarith only [hid,hε]
  obtain ⟨D,hD,E,iE,g,nE,hs,hcuts,hsum⟩ := eulerian_round c hc x hx hε
  obtain ⟨B,A,σ,π,hB,hA,hfam⟩ := amplification c h0 h1 htri hopt g hs hD hcuts hsum
    hρ (add_nonneg hX hε.le) he
  exact ⟨E,iE,inferInstance,nE,fun e => (g e).1,B,A,σ,π,
    tail_surjective (g := g) (show 1 ≤ D by omega) hcuts,hB,hA,hfam⟩

theorem order_budget {E : Type} [Fintype E] [Nonempty E] {B L t d : ℕ} (hB : 8 ≤ B)
    (ht : Fintype.card E * B * t ≤ Fintype.card (E × Fin L))
    (hd : Fintype.card E * B * (d+1)^2 ≤ Fintype.card (E × Fin L)) :
    B*t ≤ L ∧ 1+B*d^2 ≤ L := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc] at ht hd
  have ht' := Nat.le_of_mul_le_mul_left ht Fintype.card_pos
  have hd' := Nat.le_of_mul_le_mul_left hd Fintype.card_pos
  exact ⟨ht',by nlinarith [Nat.zero_le (B*d)]⟩

#print axioms copy_family
#print axioms order_budget

end DirectedGap
