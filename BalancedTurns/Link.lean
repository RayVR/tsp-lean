import TurnJoins.Paint

/-!
# The price of a root link

When the four links are paid, a missing color can need one link.
If one link is free the root has a connection in each color.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {a b : E}

open scoped Classical

theorem interior_unchanged (hg : Quartic g) (r : V) (x y : E → Bool)
    (he : ∀ e, e ∉ star g none → x e = y e) (P : Finset E) :
    pairCost (interior g r) y P ≤ pairCost (interior g r) x P := by
  letI : Nonempty V := ⟨r⟩
  have hc := interior_connected hg r
  refine sum_le_sum fun d _ => ?_
  obtain ⟨f,hf,h⟩ := repair_rank_labels hc (color y d) P
  rw [← h]
  apply labels_le_repair_rank hc
  intro e hh
  by_cases ht : e ∈ star g none
  · rcases hu : g e with ⟨_|u,_|v⟩ <;> simp [Paired.star,Paired.interior,hu] at ht ⊢
  exact hf e (by simpa [color,he e ht] using hh)

private theorem add_link (hg : Quartic g) (r : V) (x : E → Bool) (d : Bool) (P : Finset E) :
    repairRank g (color x d) P ≤
      repairRank (interior g r) (color x d) (P \ star g none) +
        if ∃ e ∈ star g none, e ∈ color x d ∨ e ∉ P then 0 else 1 := by
  obtain ⟨f,hf,h⟩ := repair_rank_labels (connected_of_four_cuts hg.cuts) (color x d) P
  have hu : (univ.image (f ∘ some)).card - 1 ≤
      repairRank (interior g r) (color x d) (P \ star g none) := by
    apply labels_le_repair_rank (interior_connected hg r)
    intro e he
    rcases hh : g e with ⟨_|u,_|v⟩ <;> simp [Paired.interior,hh]
    simpa only [hh] using hf e (by simpa [Paired.star,hh] using he)
  have hi : univ.image f = insert (f none) (univ.image (f ∘ some)) := by
    ext w
    simp [Option.exists,eq_comm]
  rw [← h,hi]
  split
  next he =>
    obtain ⟨e,hs,he⟩ := he
    have h₀ : f none ∈ univ.image (f ∘ some) := by
      have heq := hf e he
      rcases hh : g e with ⟨_|u,_|v⟩ <;> simp [Paired.star,hh] at hs heq
      · exact mem_image.mpr ⟨v,mem_univ _,heq.symm⟩
      exact mem_image.mpr ⟨u,mem_univ _,heq⟩
    rwa [insert_eq_of_mem h₀,add_zero]
  have := card_insert_le (f none) (univ.image (f ∘ some))
  omega

theorem root_cost (hg : Quartic g) (r : V) (x : E → Bool)
    (ha : a ∈ star g none) (hb : b ∈ star g none) (P : Finset E) :
    pairCost g x P + (if star g none ⊆ P then jump (x a) (x b) else 0) ≤
      pairCost (interior g r) x (P \ star g none) + if star g none ⊆ P then 1 else 0 := by
  have ht := add_link hg r x true P
  have hf := add_link hg r x false P
  rw [pairCost,pairCost,Fintype.sum_bool,Fintype.sum_bool]
  by_cases h : star g none ⊆ P
  · have hu (c : Bool) (e) (he : e ∈ star g none) (hc : x e = c) :
        ∃ i ∈ star g none, i ∈ color x c ∨ i ∉ P := ⟨e,he,.inl (by simp [color,hc])⟩
    rw [if_pos h,if_pos h]
    have h₁ := hu _ a ha rfl
    have h₂ := hu _ b hb rfl
    cases h₃ : x a <;> cases h₄ : x b <;> rw [h₃] at h₁ <;> rw [h₄] at h₂ <;>
      simp only [h₁,h₂,if_true] at ht hf <;> norm_num [jump] <;> (try split_ifs at *) <;> omega
  obtain ⟨e,he,hp⟩ := not_subset.mp h
  have hu (c : Bool) : ∃ i ∈ star g none, i ∈ color x c ∨ i ∉ P := ⟨e,he,.inr hp⟩
  rw [if_pos (hu true)] at ht
  rw [if_pos (hu false)] at hf
  rw [if_neg h,if_neg h]
  omega

#print axioms root_cost


end
end RailBridge.FactorSwap
