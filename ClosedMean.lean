import ParityRepairs
import ShoreJoin

/-!
# The cost of a connected substitution without a root

The repair selects the multiplicities of the edges between children.
Each child pays for its internal edges with its marginal law.
-/
namespace CutParityLaw

open Finset

noncomputable section


open RailBridge

variable {I B Ω : Type} [Fintype I] [Fintype B] [Fintype Ω]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {e : B → (I × Fin 4) × (I × Fin 4)}
    {μ : Ω → ℝ} {t : Ω → I → Pattern} {S : Ω → Finset B}

omit [Fintype I] in
theorem repair_choice (hr : ParityRepairLaw (lower e) S μ)
    (d : Ω → ℝ) (c : B → ℝ) (hc : ∀ b, 0 ≤ c b) :
    ∃ (x : Ω) (n : B → ℕ), Connected (lower e) (univ.filter fun b => 0 < n b) ∧
      (∀ b, Odd (n b) ↔ b ∈ S x) ∧
      d x + price c n ≤ (∑ y, μ y * d y) + 2 / 3 * ∑ b, c b := by
  classical
  obtain ⟨hw,hw₁,J,inst,z,m,hz,hz₁,_,hp,hn,hcost⟩ := hr
  have hex : (univ : Finset (J × Ω)).Nonempty := by
    obtain ⟨j,_⟩ := nonempty_of_sum_ne_zero (show ∑ j, z j ≠ 0 by rw [hz₁]; norm_num)
    obtain ⟨x,_⟩ := nonempty_of_sum_ne_zero (show ∑ x, μ x ≠ 0 by rw [hw₁]; norm_num)
    exact ⟨(j,x),mem_univ _⟩
  obtain ⟨⟨j,x⟩,_,hmin⟩ := exists_min_image univ
    (fun q : J × Ω => d q.2 + price c (m q.1 q.2)) hex
  refine ⟨x,m j x,hn j x,hp j x,?_⟩
  calc
    _ = ∑ l, z l * ∑ y, μ y * (d x + price c (m j x)) := by
      simp only [← sum_mul,hw₁,hz₁,one_mul]
    _ ≤ ∑ l, z l * ∑ y, μ y * (d y + price c (m l y)) := by
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hmin (l,y) (mem_univ _)) (hw y)) (hz l)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib]
      rw [← sum_mul,hz₁,one_mul]
      apply add_le_add le_rfl
      simp only [price,mul_sum]
      simp_rw [show ∀ l, (∑ y, ∑ b, z l * (μ y * (c b * (m l y b : ℝ)))) =
        ∑ b, ∑ y, z l * (μ y * (c b * (m l y b : ℝ))) from fun _ => sum_comm]
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      apply le_trans _ (mul_le_mul_of_nonneg_right (hcost b) (hc b))
      simp only [sum_mul,mul_sum]
      exact le_of_eq (sum_congr rfl fun l _ => sum_congr rfl fun y _ => by ring)

#print axioms repair_choice

end
end CutParityLaw
