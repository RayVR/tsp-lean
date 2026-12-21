import InteriorEdgeRank

/-!
# One partition estimate for the two colors

An exchange of samples preserves all weights and changes each color to the other color.
Thus the one-twelfth bound applies to each color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {p : I → ℝ} {x : I → E → Bool}

/-- Use one color for the partition estimate if sample exchange reverses all colors. -/
theorem edge_rank_of_flip (σ : Equiv.Perm I) (hp : ∀ i, p (σ i) = p i)
    (hx : ∀ i e, x (σ i) e = !x i e)
    (h : PartitionBounds (fun _ : I => g) (fun i => color (x i) true) p
      (fun _ => 1/12)) : EdgeRank g p x := by
  intro P f hf
  have h₁ := h P (fun i => f (i,true)) (fun i => hf (i,true))
  have h₂ := h P (fun i => f (σ i,false)) (by
    intro i e he
    apply hf (σ i,false) e
    simpa [color,hx] using he)
  have heq : (∑ i, p i * (((univ.image (f (σ i,false))).card - 1 : ℕ) : ℝ)) =
      ∑ i, p i * (((univ.image (f (i,false))).card - 1 : ℕ) : ℝ) := by
    simpa only [hp] using Equiv.sum_comp σ
      (fun i => p i * (((univ.image (f (i,false))).card - 1 : ℕ) : ℝ))
  rw [heq] at h₂
  rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by norm_num

#print axioms edge_rank_of_flip
end
end RailBridge.Paired
