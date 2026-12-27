import FactorSwaps.SixLevels

/-!
# Bipartite quartic graphs with the small cut bounds

If the order is at least four, each vertex has four distinct neighbors.
Each class then has at least four vertices. The cut bounds exclude cycles
through four or fewer vertices. The two classes also exclude a fifth edge
on five vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

variable {z : V → Bool}

private theorem forest_four (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (ha : A.Nonempty) (hs : A.card ≤ 4)
    (hn : A.card + A.card ≤ Fintype.card V) : (inside g A).card < A.card := by
  have ht := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at ht
  have hc := shore_bound hw (card_pos.mpr ha) le_rfl (by omega)
  have := paid_counts hg hl A
  omega

private theorem four_neighbors (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : Ten.CutBound g) (hn : 4 ≤ Fintype.card V) (v : V) :
    4 ≤ (univ.filter fun u => z u ≠ z v).card := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hs (e) (he : e ∈ star g v) : z (tip g v e) ≠ z v := by
    have h := hz e
    rcases star_tip he with h'|h' <;> rw [h'] at h
    · exact h.symm
    exact h
  have hi : Set.InjOn (tip g v) (star g v) := by
    intro e he f hf heq
    let A : Finset V := {v,tip g v e}
    have ha : A.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have ha' : A.Nonempty := ⟨v,mem_insert_self _ _⟩
    have h1 : (inside g A).card ≤ 1 := by
      have := forest_four hg hl hw ha' (by omega) (by omega)
      omega
    apply card_le_one_iff.mp h1
    · rcases star_tip he with h|h <;> simp [A,h]
    · rcases star_tip hf with h|h <;> simp [A,h,heq]
  have h : (star g v).image (tip g v) ⊆ univ.filter fun u => z u ≠ z v := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,hs e he⟩
  simpa [card_image_of_injOn hi,hg.degree] using card_le_card h

private theorem order_eight (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : Ten.CutBound g) (hn : 4 ≤ Fintype.card V) : 8 ≤ Fintype.card V := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v : V := Classical.arbitrary V
  obtain ⟨e,_⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
  have h₁ := four_neighbors hg hz hw hn (g e).1
  have h₂ := four_neighbors hg hz hw hn (g e).2
  have h : ∀ u, (z u ≠ z (g e).2) ↔ ¬(z u ≠ z (g e).1) := by
    intro u
    exact (by decide : ∀ x y c : Bool, x ≠ y → (c ≠ y ↔ ¬c ≠ x)) _ _ _ (hz e)
  simp_rw [h] at h₂
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (fun u => z u ≠ z (g e).1)
  rw [card_univ] at ht
  omega

private theorem five_edges (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : Ten.CutBound g) (hn : 8 ≤ Fintype.card V) (ha : A.card = 5) :
    (inside g A).card < 5 := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hmajor : ∃ b : Bool, 3 ≤ (A.filter fun v => z v = b).card := by
    have hc := filter_card_add_filter_neg_card_eq_card (s := A) fun v => z v = true
    simp only [Bool.not_eq_true] at hc
    by_cases h : 3 ≤ (A.filter fun v => z v = true).card
    · exact ⟨true,h⟩
    exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := hmajor
  let T := A.filter fun v => z v = b
  have hlow (v) (hv : v ∈ T) :
      (inside g A).card ≤ 3 + (inside g A ∩ star g v).card := by
    have h4 : (A.erase v).card = 4 := by rw [card_erase_of_mem (mem_filter.mp hv).1,ha]
    have ht := forest_four (A := A.erase v) hg hl hw (card_pos.mp (by omega)) (by omega) (by omega)
    have hs : inside g A \ star g v ⊆ inside g (A.erase v) := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
      rw [CycleMidpoint.star_iff hl] at h₂
      simp [not_or.mp h₂,mem_inside.mp h₁]
    have := card_le_card hs
    have := card_inter_add_card_sdiff (inside g A) (star g v)
    omega
  have hzero : inside g A ∩ inside g T = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun e he => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).2
    exact hz e ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  have h := sum_le_sum hlow
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,
    CycleMidpoint.shore_degrees hl,hzero,card_empty] at h
  have hle := card_le_card (inter_subset_left : inside g A ∩ border g T ⊆ inside g A)
  change 3 ≤ T.card at hb
  by_contra! h'
  nlinarith

theorem bipartite_girth (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : Ten.CutBound g) (hn : 4 ≤ Fintype.card V) : Girth g 6 := by
  have h8 := order_eight hg hz hw hn
  intro A ha hs
  by_cases h : A.card = 5
  · exact (five_edges hg hz hw h8 h).trans_eq h.symm
  exact forest_four hg (fun e h => hz e (congrArg z h)) hw ha (by omega) (by omega)

#print axioms bipartite_girth

end
end RailBridge.FactorSwap
