import LinkCuts.HalfStars

/-!
# Two balanced groups of ends at every block
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {z : V → Bool} {T : I → Finset E}

omit [Fintype I] [DecidableEq E] in
theorem star_links (g : E → V × V) (l : V → I) (i : I) :
    star (Prod.map l l ∘ g) i = border g (block l i) := by
  ext e
  simp only [star_ends,mem_border,mem_block,Function.comp_apply,Prod.map]
  by_cases h : l (g e).1 = i
  · simp [h,eq_comm]
  by_cases u : l (g e).2 = i <;> simp [u,h]

omit [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] in
theorem link_at {i : I} {e : E} (h : e ∈ star (Prod.map l l ∘ g) i) :
    e ∈ changes g l := mem_filter.mpr ⟨mem_univ _,(star_ends.mp h).1⟩

omit [Fintype I] in
theorem even_groups (hg : ∀ v, (star g v).card = 4)
    (ht : ∀ i, T i ⊆ star (Prod.map l l ∘ g) i) (hd : ∀ i, Even (T i).card)
    (i : I × Bool) : Even (star (splitEnds l T g) i).card := by
  rcases i with ⟨i,b⟩
  rw [split_star]
  have h := ht i
  cases b
  · rw [show ((star (Prod.map l l ∘ g) i).filter fun e => decide (e ∈ T i) = false) =
        star (Prod.map l l ∘ g) i \ T i by ext; simp]
    have hu := card_sdiff_add_card_eq_card h
    rw [star_links] at hu
    obtain ⟨k,hk⟩ := hd i
    rw [star_links]
    obtain ⟨m,hm⟩ := quartic_border_even g (block l i) (fun v _ => hg v)
    exact ⟨m-k,by omega⟩
  simp only [decide_eq_true_eq,filter_mem_eq_inter,inter_eq_right.mpr h]
  exact hd i

variable {p q : E → V}

omit [Fintype I] in
theorem Ends.link_count (h : Ends g (changes g l) p q) (i : I) :
    endCount (changes g l) p (block l i) + endCount (changes g l) q (block l i) =
      (star (Prod.map l l ∘ g) i).card := by
  have he : star (Prod.map l l ∘ g) i = (changes g l).filter
      fun e => l (p e) = i ∨ l (q e) = i := by
    ext e
    by_cases hn : e ∈ changes g l
    · have hx := (mem_filter.mp hn).2
      rcases h e hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [star_ends,h₁,h₂,hn,hx,or_comm]
    exact iff_of_false (fun e => hn (link_at e)) (fun e => hn (mem_filter.mp e).1)
  rw [he]
  simp only [endCount,card_filter,mem_block,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hu : l (p e) ≠ l (q e) := by
    have hx := (mem_filter.mp he).2
    rcases h e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,hx,hx.symm]
  by_cases h₁ : l (p e) = i
  · simp [h₁,show l (q e) ≠ i from fun w => hu (h₁.trans w.symm)]
  simp [h₁]

#print axioms even_groups

end
end RailBridge.SixBlock
