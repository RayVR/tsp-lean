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

omit [Fintype V] [DecidableEq V] in
theorem monochrome_price (hc : Connected g univ)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) (c : Fin 4)
    (hm : ∀ e ∈ changes g f, k e = c) :
    6 ≤ 2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) (changes g f)) := by
  let P := changes g f
  have hj (j : Fin 3) : 1 ≤ ∑ b, repairRank g (color (cut k j) b) P := by
    let b := !(pattern j.succ c)
    have h₁ : 1 ≤ repairRank g (color (cut k j) b) P := by
      by_contra! h
      have ht := (repairRank_eq_zero_iff hc _ _).mp (show repairRank g (color (cut k j) b) P = 0
        by omega)
      obtain ⟨u,v,hn⟩ := hf
      apply hn
      apply ht f _ u v
      intro e he
      by_contra heq
      have hp : e ∈ P := mem_filter.mpr ⟨mem_univ _,heq⟩
      rw [mem_union] at he
      have hh := he.resolve_right (fun h => mem_compl.mp h hp)
      have hne := (mem_filter.mp hh).2
      simp [cut,b,hm _ hp] at hne
    exact h₁.trans (single_le_sum (f := fun b => repairRank g (color (cut k j) b) P)
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  rw [Fintype.sum_prod_type]
  have ht := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  exact Nat.mul_le_mul_left 2 ht

#print axioms monochrome_price

end
end RailBridge.SixBlock
