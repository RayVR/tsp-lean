import ChordCover
import HalfCuts

/-!
# Walk covers at a midpoint

If two feasible points have walk covers, their midpoint has a walk cover.
Each unit edge of the midpoint has value 1 in the two points.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

private theorem midpoint_unit {V : Type} [Fintype V] [DecidableEq V] {x y z : V → V → ℝ}
    (hy : SubtourFeasible y) (hz : SubtourFeasible z) (hn : 3 ≤ Fintype.card V)
    (he : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x) {u v : V} (hx : x u v = 1) :
    y u v = 1 ∧ z u v = 1 := by
  have havg : (1 / 2 : ℝ) * y u v + (1 / 2 : ℝ) * z u v = x u v := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (congrFun he u) v
  have huv : u ≠ v := by
    rintro rfl
    rw [hy.diag_zero, hz.diag_zero] at havg
    linarith
  have hy1 : y u v ≤ 1 := HalfCuts.subtour_edge_le_one hn hy huv
  have hz1 : z u v ≤ 1 := HalfCuts.subtour_edge_le_one hn hz huv
  exact ⟨by linarith, by linarith⟩

theorem covered_midpoint {V : Type} [Fintype V] [DecidableEq V] {x y z : V → V → ℝ}
    (hy : SubtourFeasible y) (hz : SubtourFeasible z) (hn : 3 ≤ Fintype.card V)
    (he : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x)
    (cy : ChordLift.Covered y) (cz : ChordLift.Covered z) : ChordLift.Covered x := by
  obtain ⟨ky, hky, fy, hfy⟩ := cy
  obtain ⟨kz, hkz, fz, hfz⟩ := cz
  let k := 2 * (ky * kz)
  let E := (Fin kz × Fin (3 * ky)) ⊕ (Fin ky × Fin (3 * kz))
  have hE : Fintype.card E = 3 * k := by
    simp only [E, k, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : E ≃ Fin (3 * k) := Fintype.equivOfCardEq (by simpa using hE)
  let g : E → V → V → ℕ := Sum.elim (fun p => fy p.2) (fun p => fz p.2)
  let f : Fin (3 * k) → V → V → ℕ := fun t => g (e.symm t)
  refine ⟨k, Nat.mul_pos (by decide) (Nat.mul_pos hky hkz), f, ?_, ?_, ?_, ?_⟩
  · intro t u v
    dsimp only [f, g]
    rcases e.symm t with ⟨_, j⟩ | ⟨_, j⟩
    · exact hfy.symm j u v
    · exact hfz.symm j u v
  · intro t c hc
    dsimp only [f, g]
    rcases e.symm t with ⟨_, j⟩ | ⟨_, j⟩
    · exact hfy.cut j c hc
    · exact hfz.cut j c hc
  · intro u v
    have havg : (1 / 2 : ℝ) * y u v + (1 / 2 : ℝ) * z u v = x u v := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (congrFun he u) v
    have hsum : (∑ t, f t u v) = kz * (∑ j, fy j u v) + ky * (∑ j, fz j u v) := by
      have hre : (∑ t, f t u v) = ∑ s : E, g s u v :=
        e.symm.sum_comp (fun s => g s u v)
      rw [hre]
      simp [E, g, Fintype.sum_sum_type, Fintype.sum_prod_type, nsmul_eq_mul]
    rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hby := mul_le_mul_of_nonneg_left (hfy.bound u v) (Nat.cast_nonneg kz)
    have hbz := mul_le_mul_of_nonneg_left (hfz.bound u v) (Nat.cast_nonneg ky)
    calc
      (kz : ℝ) * ((∑ j, fy j u v : ℕ) : ℝ) + (ky : ℝ) * ((∑ j, fz j u v : ℕ) : ℝ) ≤
          (kz : ℝ) * (4 * (ky : ℝ) * y u v) + (ky : ℝ) * (4 * (kz : ℝ) * z u v) :=
        add_le_add hby hbz
      _ = 4 * (k : ℝ) * x u v := by
        rw [← havg]
        simp only [k, Nat.cast_mul, Nat.cast_ofNat]
        ring
  · intro t u v hxu
    obtain ⟨hyu, hzu⟩ := midpoint_unit hy hz hn he hxu
    dsimp only [f, g]
    rcases e.symm t with ⟨_, j⟩ | ⟨_, j⟩
    · exact hfy.unit j u v hyu
    · exact hfz.unit j u v hzu

#print axioms covered_midpoint

end
end ChordLift
