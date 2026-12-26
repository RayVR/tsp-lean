import LaminarBits
import HammingTargets

/-!
# Two data bits on the LP side of the comparison

The full demand specifies the tour target. The other side can use a
different projection for each length. Each column then has three entries,
one for parity and two for a nonzero label.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The side that needs nonnegative bit prices needs only two data coordinates. -/
theorem comparison_two_bits {ρ : ℝ} (hρ : 0 ≤ ρ) (r : V) :
    Comparison r ρ ↔
    ∀ L : AddGroupSeminorm (Option V × V → 𝔽),
    ∃ (d : V → Bool → 𝔽) (H : AddGroupSeminorm (Option Bool × V → 𝔽)),
      (∑ v, d v) = 0 ∧ (∀ v, d v ≠ 0) ∧ Hamming H ∧
      Short (distance L (block V)) H (block Bool) ∧
      L (target r) ≤ ρ * H (∑ v, (block Bool v).linear (d v)) := by
  constructor
  · intro h L
    obtain ⟨d,H,x,hd,hp,hH,hs,hx,he⟩ := two_bit_hamming r (distance_symm L (block V))
      (distance_self _ _) (distance_nonneg _ _) (distance_triangle _ _)
    obtain ⟨F,hF,hf,hb⟩ := h L
    refine ⟨d,H,hd,hp,hH,hs,?_⟩
    rw [he]
    exact hb.trans (mul_le_mul_of_nonneg_left (hF.bound r hf (demand_zero r) hx.1) hρ)
  intro h L
  obtain ⟨d,H,hd,_,hH,hs,hb⟩ := h L
  obtain ⟨F,x,hF,hf,hx,he⟩ := exact_hamming r (distance_symm L (block V))
    (distance_self _ _) (distance_nonneg _ _) (distance_triangle _ _)
  refine ⟨F,hF,hf,?_⟩
  rw [he]
  exact hb.trans (mul_le_mul_of_nonneg_left (hH.bound r hs hd hx) hρ)

#print axioms comparison_two_bits

end
end RailBridge.Transport
