import TurnMix.Bipartite

/-!
# A factor that separates two edges

Take an even set with different bits at the two edges. At a vertex
where the set has degree two, mark its two edges. The split matching
then gives two factors of degree two related by symmetric difference.
One of them separates the specified edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

omit [Fintype V] in
private theorem select_turn (hg : Quartic g) (Y : Finset E) (v : V) :
    ∃ a b, (a ∈ star g v ∧ b ∈ star g v ∧ a ≠ b) ∧
      ((Y ∩ star g v).card = 2 → Y ∩ star g v = {a,b}) := by
  by_cases h : (Y ∩ star g v).card = 2
  · obtain ⟨a,b,he,ht⟩ := card_eq_two.mp h
    have hs : ({a,b} : Finset E) ⊆ star g v := ht ▸ inter_subset_right (s₁ := Y)
    exact ⟨a,b,⟨hs (by simp),hs (by simp),he⟩,fun _ => ht⟩
  obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp (show 1 < (star g v).card by rw [hg.degree]; decide)
  exact ⟨a,b,⟨ha,hb,he⟩,fun h' => False.elim (h h')⟩

omit [Fintype V] in
private theorem flip_degree (hg : Quartic g) (he : EvenState g Y)
    (hX : (X ∩ star g v).card = 2)
    (ht : (Y ∩ star g v).card = 2 → (X ∩ star g v ∩ Y).card = 1) :
    (((X \ Y) ∪ (Y \ X)) ∩ star g v).card = 2 := by
  have hu : ((X \ Y) ∪ (Y \ X)) ∩ star g v =
      ((X ∩ star g v) \ Y) ∪ ((Y ∩ star g v) \ X) := by ext; simp; tauto
  have hd : Disjoint ((X ∩ star g v) \ Y) ((Y ∩ star g v) \ X) := by
    exact disjoint_left.mpr fun e hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp (mem_sdiff.mp hy).1).1
  rw [hu,card_union_of_disjoint hd]
  have h₁ := card_sdiff_add_card_inter (X ∩ star g v) Y
  have h₂ := card_sdiff_add_card_inter (Y ∩ star g v) X
  rw [show Y ∩ star g v ∩ X = X ∩ star g v ∩ Y by ext; simp; tauto] at h₂
  have hy := CycleMidpoint.degree_even he v
  rw [Nat.even_iff] at hy
  have hl := card_le_card (inter_subset_right (s₁ := Y) (s₂ := star g v))
  rw [hg.degree] at hl
  by_cases h : (Y ∩ star g v).card = 4
  · have hs := eq_of_subset_of_card_le inter_subset_right
      (show (star g v).card ≤ (Y ∩ star g v).card by rw [hg.degree,h])
    have hf : X ∩ star g v ⊆ Y := inter_subset_right.trans (hs ▸ inter_subset_left (s₂ := star g v))
    rw [inter_eq_left.mpr hf] at h₁ h₂
    omega
  omega

theorem separating_factor (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hab : a ≠ b) :
    ∃ X : Finset E, (∀ v, (X ∩ star g v).card = 2) ∧ ¬ (a ∈ X ↔ b ∈ X) := by
  obtain ⟨q,hq,ha,hb,_⟩ := incidence_flow hg.cuts hab
  let Y := color (fun e => decide (q e = 1)) true
  have he : EvenState g Y := hq.even (CycleMidpoint.quartic_even hg) true
  choose c d hm ht using select_turn hg Y
  obtain ⟨y,_,hy,hc⟩ := bipartite_marks hg z hz c d hm
  let X := univ.filter fun e => y e = 0
  have hX (v) : (X ∩ star g v).card = 2 := by
    simpa only [X,filter_inter,univ_inter] using hc v 0
  by_cases h : a ∈ X ↔ b ∈ X
  · have h₁ : a ∈ Y := by simp [Y,color,ha]
    have h₂ : b ∉ Y := by simp [Y,color,hb]
    refine ⟨(X \ Y) ∪ (Y \ X),fun v => flip_degree hg he (hX v) ?_,by simp [h₁,h₂,h]⟩
    intro hh
    rw [inter_assoc,inter_comm (star g v) Y,ht v hh]
    have hw := (show ∀ i j : ZMod 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)
      by decide) _ _ (hy v)
    rcases hw with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      rw [inter_comm,← filter_mem_eq_inter] <;> simp [X,h₃,h₄,filter_insert,filter_singleton]
  exact ⟨X,hX,h⟩

#print axioms separating_factor


end
end RailBridge.FactorSwap
