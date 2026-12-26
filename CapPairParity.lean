import CapPairFold

/-!
# Equal boundaries on the two words

The incident counts on the two ports of a path agree. The sum of their
values in the binary field is zero. Triangle sides vanish on contraction.
-/

namespace RailBridge.CapWord

open Finset Subdivision.LineCore
noncomputable section

local notation "𝔽" => ZMod 2

variable {E I J A : Type} [Fintype E] [DecidableEq E]
    {R : Equiv.Perm (E × Bool)} {U : Word I (E × Bool)} {W : Word J (E × Bool)}

private theorem side_sum {F : Finset (E × Bool)} (hf : CapComplement R F) (z : E → 𝔽) :
    ∑ p : E × Bool, (if p ∈ F then z p.1 - z (R p).1 else 0) = 0 := by
  simp_rw [CharTwo.sub_eq_add]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_ports R F (fun p => z p.1),
    Fintype.sum_prod_type]
  refine sum_eq_zero (fun e _ => ?_)
  rw [Fintype.sum_bool,hf.2]
  exact CharTwo.add_self_eq_zero _

variable [Fintype I] [Fintype J]

theorem Pair.boundary_eq (h : Pair R U W) {q : E → A} (hq : Collapse R q)
    {F : Finset (E × Bool)} (hf : CapComplement R F) (p : A → 𝔽) :
    boundary (fold U (fun a => q a.1)) (fun i => decide (U.pos i ∈ F)) p =
    boundary (fold W (fun a => q a.1)) (fun j => decide (W.pos j ∈ F)) p := by
  have he := side_sum hf (p ∘ q)
  rw [h.sum _ (by intro a ha; simp [hq.same a ha])] at he
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  simpa only [boundary,fold,Function.comp_apply,decide_eq_true_eq,h.left,h.right] using he

/-- Each row gives four cap choices before the addition of doubled sides. -/
theorem Pair.complete [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    [Fintype A] [DecidableEq A] [Nonempty A] (h : Pair R U W)
    {q : E → A} (hq : Collapse R q)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    {k : ℕ} (F : Fin (3*k) → Finset (E × Bool))
    (hp : ∀ a, CapComplement R (F a)) (hu : ∀ p, (∑ a, useArc (F a) p) = 2*k) :
    let X := fun a i => decide (U.pos i ∈ F a)
    let Y := fun a j => decide (W.pos j ∈ F a)
    ∃ m : ℕ, 0 < m ∧ ∃ T : Fin (3*m) → Fin (3*k) × Bool × Bool → Finset (I ⊕ J),
      (∀ s r, Connected (ends (fold U (fun a => q a.1)) (fold W (fun a => q a.1)))
        (selected X Y r ∪ T s r)) ∧
      ∀ e, (∑ s, ∑ r, ((if e ∈ selected X Y r then 1 else 0) +
        2 * (if e ∈ T s r then 1 else 0))) ≤ 8 * (m * (3*k)) := by
  intro X Y
  have hx : Rates (fold U (fun a => q a.1)) X := change_rates F hp hu U h.left
  have hy : Rates (fold W (fun a => q a.1)) Y := change_rates F hp hu W h.right
  simpa only [Fintype.card_fin] using connected_choices (h.cuts hq h4) hs ht hx hy
    (fun a => h.boundary_eq hq (hp a))

#print axioms Pair.complete

end
end RailBridge.CapWord
