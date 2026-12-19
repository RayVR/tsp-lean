import TriangleWiring
import PinIncidence

/-!
# Equal-weight patterns from a port map

Each port of a child has a color in `Fin 4`.
Each internal edge connects two ports of the same color.
Equal weights on the 6 patterns of `corner 0` give the same parity at each root port.
They also give the same parity at the two ends of each internal edge.
-/
namespace CutParityLaw

open Finset

noncomputable section

/-- A port map gives an equal-weight law on the 6 patterns of `corner 0` for the root, all children, and all internal edges. -/
theorem color_pairs {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (κ : I → Equiv.Perm (Fin 4))
    (hr : ∀ j, κ (u j).1 (u j).2 = j)
    (he : ∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (r : Ω → Pattern) (t : Ω → I → Pattern)
      (S : Ω → Finset B),
      (∀ x, 0 ≤ μ x) ∧
      (∑ x, μ x = 1) ∧
      Projects μ r (corner 0) ∧
      (∀ i, Projects μ (fun x => t x i) (corner 0)) ∧
      (∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2) ∧
      ∀ x, 0 < corner 0 (r x).1 (r x).2 ∧
        (∀ i, 0 < corner 0 (t x i).1 (t x i).2) ∧
        (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
        (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
          (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x)) := by
  let μ : Fin 3 × Bool → ℝ := fun _ => 1 / 6
  let r : Fin 3 × Bool → Pattern := fun x => (x.1.castSucc, x.2)
  let t : Fin 3 × Bool → I → Pattern := fun x i => Cycle.reorderPattern (κ i).symm (r x)
  let S : Fin 3 × Bool → Finset B := fun x =>
    univ.filter fun b => parity (r x) (κ (e b).1.1 (e b).1.2) = true
  have hμ : ∀ x, 0 ≤ μ x := fun _ => by norm_num [μ]
  have hsum : ∑ x, μ x = 1 := by
    simp only [μ, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num
  have hproj_r : Projects μ r (corner 0) := by
    intro s b
    fin_cases s <;> cases b <;>
      simp [μ, r, corner, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  have hproj_t : ∀ i, Projects μ (fun x => t x i) (corner 0) := fun i =>
    Triangles.reorder_uniform hproj_r (κ i).symm
  have ht_parity (x : Fin 3 × Bool) (i : I) (j : Fin 4) :
      parity (t x i) j = parity (r x) (κ i j) := by
    simpa only [t, Equiv.symm_apply_apply] using
      Cycle.reorderPattern_parity (κ i).symm (r x) (κ i j)
  have hpos {p : Fin 3 × Bool → Pattern} (hp : Projects μ p (corner 0)) (x : Fin 3 × Bool) :
      0 < corner 0 (p x).1 (p x).2 := by
    have hle : μ x ≤ ∑ y, if p y = p x then μ y else 0 := by
      simpa only [↓reduceIte] using
        single_le_sum (f := fun y => if p y = p x then μ y else 0)
          (fun y _ => by dsimp only; split <;> [exact hμ y; exact le_rfl]) (mem_univ x)
    have hμpos : 0 < μ x := by norm_num [μ]
    have heq : (∑ y, if p y = p x then μ y else 0) = corner 0 (p x).1 (p x).2 := hp (p x).1 (p x).2
    linarith
  have hhalf : ∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2 := by
    intro b
    have hm : (∑ x, if b ∈ S x then μ x else 0) =
        ∑ x, if parity (r x) (κ (e b).1.1 (e b).1.2) then μ x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      simp [S]
    rw [hm, Cycle.sample_bitMass hproj_r]
    exact (feasibleRegion_iff_moments.mp ⟨(corner_valid 0).1, (corner_valid 0).2.1⟩).2.1 _
  refine ⟨Fin 3 × Bool, inferInstance, μ, r, t, S, hμ, hsum, hproj_r, hproj_t, hhalf, fun x => ?_⟩
  refine ⟨hpos hproj_r x, fun i => hpos (hproj_t i) x, fun j => ?_, fun b => ?_⟩
  · rw [ht_parity, hr j]
  · simp only [ht_parity, S, mem_filter, mem_univ, true_and, he b, and_self]

#print axioms color_pairs

end
end CutParityLaw
