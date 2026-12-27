import TurnJoins.Base

/-!
# The reference split at a cut

Count each edge once on each side of the bipartition. The degree
at the contracted vertex must equal two if it does at all other vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

private theorem signed_degree {z : V → Bool}
    (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (b : Bool) (Y : Finset E) :
    ∑ v, ((Y ∩ star g v).card : ℤ) * (if z v = b then 1 else -1) = 0 := by
  let s (v : V) : ℤ := if z v = b then 1 else -1
  have h (e : E) : ∑ v, (if e ∈ star g v then s v else 0) = 0 := by
    by_cases he : (g e).1 = (g e).2
    · simp [Paired.star,he]
    have hw (v : V) : (if e ∈ star g v then s v else 0) =
        (if (g e).1 = v then s v else 0) + (if (g e).2 = v then s v else 0) := by
      by_cases hx : (g e).1 = v
      · subst v
        simp [Paired.star,Ne.symm he]
      simp [Paired.star,hx]
    simp_rw [hw]
    rw [sum_add_distrib]
    simp only [sum_ite_eq,mem_univ,if_true]
    exact (show ∀ k l t : Bool, k ≠ l →
      (if k = t then (1:ℤ) else -1) + (if l = t then 1 else -1) = 0 by decide) _ _ b (hz e he)
  have hd (v : V) : ((Y ∩ star g v).card : ℤ) * s v =
      ∑ e ∈ Y, if e ∈ star g v then s v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  change ∑ v, ((Y ∩ star g v).card : ℤ) * s v = 0
  simp_rw [hd]
  rw [sum_comm]
  simp only [h,sum_const_zero]

theorem TenPiece.root_two {a : E → Option V × Option V}
    (h : TenPiece a) (ha : Quartic a) (hX : ∀ v, (X ∩ star a (some v)).card = 2) :
    (X ∩ star a none).card = 2 := by
  obtain ⟨z,hz⟩ := h.sides
  have h₁ := signed_degree hz (z none) X
  have h₂ := signed_degree hz (z none) univ
  rw [Fintype.sum_option] at h₁ h₂
  simp only [univ_inter,ha.degree,hX,Nat.cast_ofNat,if_true,mul_one,← mul_sum] at h₁ h₂
  omega

#print axioms TenPiece.root_two


end
end RailBridge.FactorSwap
