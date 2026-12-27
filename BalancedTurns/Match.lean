import BalancedTurns.Pins

/-!
# The two completions of a balanced cut

The reference factor uses equally many links of either class.
Only one choice of partners must respect this factor.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

omit [Fintype V] in
private theorem border_sum (S : Finset V) (X : Finset E) (s : V → ℤ)
    (hs : ∀ e, (g e).1 ≠ (g e).2 → s (g e).1 + s (g e).2 = 0) :
    ∑ v ∈ S, ((X ∩ star g v).card : ℤ) * s v =
      ∑ e ∈ border g S, if e ∈ X then s (pin g S e) else 0 := by
  have hd (v : V) : ((X ∩ star g v).card : ℤ) * s v =
      ∑ e ∈ X, if e ∈ star g v then s v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  have he (e) : (∑ v ∈ S, if e ∈ star g v then s v else 0) =
      if e ∈ border g S then s (pin g S e) else 0 := by
    by_cases hu : (g e).1 = (g e).2
    · simp [Paired.star,mem_border,hu]
    have hw (v : V) : (if e ∈ star g v then s v else 0) =
        (if (g e).1 = v then s v else 0) + (if (g e).2 = v then s v else 0) := by
      by_cases hx : (g e).1 = v
      · subst v
        simp [Paired.star,Ne.symm hu]
      simp [Paired.star,hx]
    simp_rw [hw]
    rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
    by_cases hl : (g e).1 ∈ S <;> by_cases hr : (g e).2 ∈ S <;>
      simp [pin,mem_border,hl,hr,hs e hu]
  simp_rw [hd]
  rw [sum_comm]
  simp_rw [he]
  rw [← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,inter_comm]

omit [Fintype V] in
theorem FourLinks.matching (h : FourLinks g S a b c d)
    (hg : Quartic g) (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (hz₁ : z (pin g S b) = z (pin g S a)) (hz₂ : z (pin g S c) ≠ z (pin g S a))
    (hz₃ : z (pin g S d) ≠ z (pin g S a))
    (hx : ∀ v, (X ∩ star g v).card = 2) :
    ((a ∈ X ↔ c ∈ X) ∧ (b ∈ X ↔ d ∈ X)) ∨ ((a ∈ X ↔ d ∈ X) ∧ (b ∈ X ↔ c ∈ X)) := by
  let s (v : V) : ℤ := if z v = z (pin g S a) then 1 else -1
  have hs (e) (he : (g e).1 ≠ (g e).2) : s (g e).1 + s (g e).2 = 0 :=
    (show ∀ k l t : Bool, k ≠ l →
      (if k = t then (1:ℤ) else -1) + (if l = t then 1 else -1) = 0 by decide) _ _ _ (hz e he)
  have h₁ := border_sum S univ s hs
  have h₂ := border_sum S X s hs
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h.ne
  have ha : a ∉ ({b,c,d} : Finset E) := by simp [hab,hac,had]
  have hb : b ∉ ({c,d} : Finset E) := by simp [hbc,hbd]
  have hc : c ∉ ({d} : Finset E) := by simp [hcd]
  simp only [h.cut,sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton,
    univ_inter,hg.degree,hx,Nat.cast_ofNat,← mul_sum,mem_univ,if_true,
    s,hz₁,hz₂,hz₃,if_false] at h₁ h₂
  by_cases h₃ : a ∈ X <;> by_cases h₄ : b ∈ X <;>
    by_cases h₅ : c ∈ X <;> by_cases h₆ : d ∈ X <;>
    simp [h₃,h₄,h₅,h₆] at h₂ ⊢ <;> omega

#print axioms FourLinks.matching


end
end RailBridge.FactorSwap
