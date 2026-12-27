import LinkCuts.Groups

/-!
# Orient half of any even selection out of each block

Each block also has the same total number of tails and heads.
The choices in different blocks can share links.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {z : V → Bool} {T : I → Finset E}

theorem orient_groups (hg : ∀ v, (star g v).card = 4)
    (ht : ∀ i, T i ⊆ star (Prod.map l l ∘ g) i) (hd : ∀ i, Even (T i).card) :
    ∃ p q, Ends g (changes g l) p q ∧
      (∀ i, endCount (changes g l) p (block l i) = endCount (changes g l) q (block l i)) ∧
      ∀ i, 2 * ((T i).filter fun e => l (p e) = i).card = (T i).card := by
  obtain ⟨t,htail,hc⟩ := half_stars (splitEnds_nonloop l T g) (even_groups hg ht hd)
  let p (e) := if (splitEnds l T g e).1 = t e then (g e).1 else (g e).2
  let q (e) := if (splitEnds l T g e).1 = t e then (g e).2 else (g e).1
  have h : Ends g (changes g l) p q := by
    intro e _
    by_cases he : (splitEnds l T g e).1 = t e <;> simp [p,q,he]
  have hp (e) (he : e ∈ changes g l) : t e = (l (p e),decide (e ∈ T (l (p e)))) := by
    have hw := (star_ends.mp (htail e he)).2
    by_cases ha : (splitEnds l T g e).1 = t e
    · rw [show p e = (g e).1 from if_pos ha]
      exact ha.symm
    rw [show p e = (g e).2 from if_neg ha]
    exact (hw.resolve_left ha).symm
  have hw (i b) : 2 * (((changes g l).filter fun e => l (p e) = i).filter
      fun e => decide (e ∈ T i) = b).card =
      ((star (Prod.map l l ∘ g) i).filter fun e => decide (e ∈ T i) = b).card := by
    rw [← split_star,← hc,filter_filter]
    congr 2
    refine filter_congr fun e he => ?_
    rw [hp e he]
    by_cases hh : l (p e) = i <;> simp [hh]
  refine ⟨p,q,h,fun i => ?_,fun i => ?_⟩
  · have hh (X : Finset E) :
        (X.filter fun e => decide (e ∈ T i) = true).card +
        (X.filter fun e => decide (e ∈ T i) = false).card = X.card := by
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      rw [filter_mem_eq_inter,show X.filter (fun e => e ∉ T i) = X \ T i by ext; simp]
      exact Nat.add_comm _ _ |>.trans (card_sdiff_add_card_inter X (T i))
    have hu := congrArg₂ (· + ·) (hw i true) (hw i false)
    dsimp only at hu
    rw [← mul_add,hh,hh,← h.link_count i] at hu
    simp only [endCount,mem_block] at hu ⊢
    omega
  have ha := hw i true
  have hn :
      (((changes g l).filter fun e => l (p e) = i).filter fun e => decide (e ∈ T i) = true) =
        (T i).filter fun e => l (p e) = i := by
    ext e
    by_cases he : e ∈ T i
    · simp [he,link_at (ht i he)]
    simp [he]
  rw [hn] at ha
  simpa only [decide_eq_true_eq,filter_mem_eq_inter,inter_eq_right.mpr (ht i)] using ha

#print axioms orient_groups

end
end RailBridge.SixBlock
