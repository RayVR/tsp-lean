import CapWordCompletion
import CapRepair
import IntegralLoads

/-!
# A uniform list of changes for the rank bound

Signed side prices impose the exact marginal on the retained sides.
Since a port always retains one or two sides, its change rate is two thirds.
-/

namespace RailBridge.CapWord
open Finset Subdivision.LineCore
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}

theorem retained_rows (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : Fin (3*k) → Finset (E × Bool),
      (∀ a, CapComplement R (F a)) ∧ ∀ p, (∑ a, useArc (F a) p) = 2*k := by
  classical
  let S := {F : Finset (E × Bool) // CapComplement R F}
  let cost (F : S) (e : (E × Bool) × Bool) : ℕ :=
    if e.2 then useArc F.val e.1 else 1 - useArc F.val e.1
  let b (e : (E × Bool) × Bool) : ℕ := if e.2 then 2 else 1
  obtain ⟨k,hk,f,hf⟩ := uniform_load 3 (by decide) cost b (by
    intro w _
    obtain ⟨F,hF,_,hp⟩ := cap_price hR h4 h2 (fun p => w (p,true) - w (p,false))
    refine ⟨⟨F,hF⟩,?_⟩
    have he (p : E × Bool) :
        (∑ t : Bool, (cost ⟨F,hF⟩ (p,t) : ℝ) * w (p,t)) =
          (if p ∈ F then w (p,true) - w (p,false) else 0) + w (p,false) := by
      by_cases h : p ∈ F <;> simp [Fintype.sum_bool,cost,useArc,h]
    rw [Fintype.sum_prod_type]
    conv => rhs; rw [Fintype.sum_prod_type]
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [Fintype.sum_bool,b,if_true,Bool.false_eq_true,if_false,Nat.cast_ofNat,
      Nat.cast_one,sum_add_distrib,← mul_sum]
    simp only [sum_sub_distrib] at hp ⊢
    linarith)
  refine ⟨k,hk,fun a => (f a).val,fun a => (f a).property,fun p => ?_⟩
  have he := hf (p,true)
  have ho := hf (p,false)
  simp only [cost,b,if_true,Bool.false_eq_true,if_false,Nat.mul_one] at he ho
  have hs := sum_congr (s₁ := univ) rfl (fun a _ =>
    show useArc (f a).val p + (1 - useArc (f a).val p) = 1 by
      unfold useArc
      split <;> decide)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hs
  dsimp only
  omega

omit [Fintype E] in
theorem change_rates {I : Type} {k : ℕ} (F : Fin (3*k) → Finset (E × Bool))
    (hp : ∀ a, CapComplement R (F a)) (hu : ∀ p, (∑ a, useArc (F a) p) = 2*k)
    (U : Word I (E × Bool)) (h : ∀ i, U.pos (U.next i) = R (U.pos i)) :
    Rates U (fun a i => decide (U.pos i ∈ F a)) := by
  intro i
  have he : U.pos (U.next.symm i) = R.symm (U.pos i) := by
    apply R.injective
    rw [← h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hh (a) : (if Change U (fun t => decide (U.pos t ∈ F a)) i then 1 else 0) +
      (useArc (F a) (U.pos i) + useArc (F a) (R.symm (U.pos i))) = 2 := by
    have hl := (hp a).1 (U.pos i)
    by_cases hv : U.pos i ∈ F a <;> by_cases hw : R.symm (U.pos i) ∈ F a <;>
      simp [Change,he,useArc,portDegree,hv,hw] at hl ⊢
  have hs := sum_congr (s₁ := univ) rfl (fun a _ => hh a)
  simp only [sum_add_distrib,hu,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  simp only [Fintype.card_fin]
  omega

#print axioms retained_rows

end
end RailBridge.CapWord
