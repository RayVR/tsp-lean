import LinkPairs.Parallel

/-!
# A monochromatic cut cannot pay for the six factors

Every split misses the cut in one row. Two copies of each row
need at least six units from the cut, even when all other edges
are free.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

omit [Fintype I] [DecidableEq V] in
theorem monochrome_parts (hc : Connected g univ) (f : V → I) (c : Fin 4)
    (hm : ∀ e ∈ changes g f, k e = c) :
    6 * ((univ.image f).card - 1) ≤
      2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) (changes g f)) := by
  let P := changes g f
  have hj (j : Fin 3) :
      (univ.image f).card - 1 ≤ ∑ b, repairRank g (color (cut k j) b) P := by
    let b := !(pattern j.succ c)
    have h₁ : (univ.image f).card - 1 ≤ repairRank g (color (cut k j) b) P := by
      refine labels_le_repair_rank hc f fun e he => ?_
      by_contra heq
      have hp : e ∈ P := mem_filter.mpr ⟨mem_univ _,heq⟩
      have hne := (mem_filter.mp (he.resolve_right (not_not.mpr hp))).2
      simp [cut,b,hm _ hp] at hne
    exact h₁.trans (single_le_sum (f := fun b => repairRank g (color (cut k j) b) P)
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  rw [Fintype.sum_prod_type]
  have ht := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  exact (mul_assoc 2 3 _).le.trans (Nat.mul_le_mul_left 2 ht)

omit [DecidableEq V] in
theorem monochrome_price (hc : Connected g univ)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) (c : Fin 4)
    (hm : ∀ e ∈ changes g f, k e = c) :
    6 ≤ 2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) (changes g f)) := by
  obtain ⟨u,v,hne⟩ := hf
  have ht : 1 < (univ.image f).card := one_lt_card.mpr
    ⟨f u,mem_image_of_mem _ (mem_univ u),f v,mem_image_of_mem _ (mem_univ v),hne⟩
  exact le_trans (by omega) (monochrome_parts hc f c hm)

#print axioms monochrome_parts
#print axioms monochrome_price

end
end RailBridge.SixBlock
