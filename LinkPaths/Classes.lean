import LinkPaths.Turns

/-!
# Three connected classes of links

Three disjoint branchings give different classes to the outgoing
links at each vertex. Rotate the class for parity across three orders.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool} {c : E → Fin 3}

omit [DecidableEq B] in
/-- Each cyclic order gives a pair of connected even rows.
The bits on the two fixed classes are opposite. -/
theorem cyclic_colors (hc : ∀ i, Connected (baseSix a) (univ.filter fun e => c e = i)) :
    ∃ x : Fin 3 → E → Bool,
      (∀ j b, Connected (baseSix a) (color (x j) b) ∧ EvenState (baseSix a) (color (x j) b)) ∧
      ∀ i e, c e ≠ i → x i e = decide (c e = i + 1) := by
  let R (i : Fin 3) := univ.filter fun e => c e = i
  have hu (e) : (∑ j, if e ∈ R j then 1 else 0 : ℕ) ≤ 1 := by simp [R]
  obtain ⟨x,hx,h₁,h₂⟩ := cyclic_sets (quotient_even _) R hc hu
  refine ⟨fun i => x (i+1),fun i => hx _,fun i e he => ?_⟩
  by_cases hh : c e = i+1
  · rw [decide_eq_true hh]
    exact h₁ _ _ (by simp [R,hh])
  have hf : c e = i+1+1 :=
    (by decide : ∀ r s : Fin 3, r ≠ s → r ≠ s+1 → r = s+1+1) _ _ he hh
  rw [decide_eq_false hh]
  exact h₂ _ _ (by simp [R,hf])

/-- One connected class per outgoing edge at each vertex.
The classes are chosen before any changes to the paths. -/
theorem tail_classes [Nonempty B]
    (ho : ∀ v, (univ.filter fun e => (baseSix a e).1 = v).card = 3)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∃ c : E → Fin 3, (∀ i, Connected (baseSix a) (univ.filter fun e => c e = i)) ∧
      ∀ e f, e ≠ f → (baseSix a e).1 = (baseSix a f).1 → c e ≠ c f := by
  obtain ⟨R,hr,hu,hs⟩ := outgoing_sets ho (three_exits ho h6)
  have h (e) : ∃ i, e ∈ R i := by
    let v := (baseSix a e).1
    let S := univ.filter fun f => (baseSix a f).1 = v
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (S.erase e).card by
      rw [card_erase_of_mem (show e ∈ S by simp [S,v]),show S.card = 3 from ho v]
      decide)
    obtain ⟨hn,hv⟩ := mem_erase.mp hf
    obtain ⟨i,_,_,hi,_⟩ := hs e f hn.symm (mem_filter.mp hv).2.symm
    exact ⟨i,hi⟩
  choose c h using h
  have hh (i e) (he : e ∈ R i) : c e = i := by
    have hi := hu e
    rw [← card_filter] at hi
    exact card_le_one.mp hi (c e) (mem_filter.mpr ⟨mem_univ _,h e⟩) i
      (mem_filter.mpr ⟨mem_univ _,he⟩)
  refine ⟨c,fun i => connected_mono (hr i)
    (fun e he => mem_filter.mpr ⟨mem_univ _,hh i e he⟩),?_⟩
  intro e f hn ht
  obtain ⟨i,j,hij,hi,hj⟩ := hs e f hn ht
  rwa [hh _ _ hi,hh _ _ hj]

#print axioms cyclic_colors
#print axioms tail_classes

end
end RailBridge.SixBlock
