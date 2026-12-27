import TurnMix.Contacts
import SixBlocks.Separation

/-!
# Internal components need exits to the other vertices

The graph on the large free parts has no edges between different
components. Their exits all go to the exterior.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open SixBlock

omit [Fintype V] in
private theorem restricted_border {e : E} (ha : A ∈ (clusters g univ L).parts)
    (he : e ∈ border g A) :
    e ∈ border g L ∧ pin g L e ∈ A := by
  have hs := (mem_clusters.mp ha).2.1
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ L := fun h => hs h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ L := fun h => hs h
  have hn : ¬ ((g e).1 ∈ L ∧ (g e).2 ∈ L) := fun h =>
    disjoint_left.mp (mem_clusters.mp ha).2.2.2 (mem_univ _)
      (mem_inter.mpr ⟨mem_inside.mpr h,he⟩)
  have ht := mem_border.mp he
  rw [mem_border,pin]
  split <;> tauto

omit [Fintype V] in
theorem restricted_exits (g : E → V × V) (L : Finset V) :
    (∑ A ∈ (clusters g univ L).parts, (border g A).card) ≤ (border g L).card := by
  let P := clusters g univ L
  let f (e : E) := P.part (pin g L e)
  have h : (border g L).card =
      ∑ A ∈ P.parts, ((border g L).filter fun e => f e = A).card :=
    card_eq_sum_card_fiberwise fun e he => P.part_mem.mpr (pin_mem he)
  rw [h]
  refine sum_le_sum fun A ha => card_le_card fun e he => ?_
  obtain ⟨hb,hp⟩ := restricted_border ha he
  exact mem_filter.mpr ⟨hb,P.part_eq_of_mem ha hp⟩

private theorem restricted_size (ha : A ∈ (clusters g univ (large g D)).parts) :
    4 ≤ A.card := by
  obtain ⟨hn,hs,_,hd⟩ := mem_clusters.mp ha
  refine large_size (D := D) ?_ hs hn
  intro e he
  by_contra hb
  have hm := mem_border.mpr hb
  exact disjoint_left.mp hd (mem_univ e)
    (mem_inter.mpr ⟨(large_closed g D).inside_of_border hs he hm,hm⟩)

theorem large_exits {n : ℕ} (hw : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (univ \ A).card →
    n ≤ (border g A).card) (D : Finset E) :
    n * (clusters g univ (large g D)).parts.card ≤ (border g (large g D)).card + n := by
  let P := clusters g univ (large g D)
  by_cases h : P.parts.card ≤ 1
  · exact (Nat.mul_le_mul_left n h).trans (by simp)
  have hb (A) (ha : A ∈ P.parts) : n ≤ (border g A).card := by
    obtain ⟨B,hB,hne⟩ := exists_mem_ne (not_le.mp h) A
    refine hw A (restricted_size ha) ((restricted_size hB).trans (card_le_card ?_))
    exact fun v hv => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hB ha hne) hv⟩
  have hh := (sum_le_sum hb).trans (restricted_exits g (large g D))
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  exact hh.trans (Nat.le_add_right _ _)

#print axioms large_exits

end
end RailBridge.FactorSwap
