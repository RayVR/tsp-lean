import SparseCuts.Local

/-!
# Residual cuts with a single core vertex on one side

An unmarked vertex has degree six in the residual graph.
If the shore includes other vertices, count their incidences with
the connectors. The original internal edges either touch the unique
core vertex or belong to the connectors.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem contacts_bound (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : Apart g 1 S) {v : V} (hv : v ∈ W) (hn : v ∉ vertices g S) :
    (S ∩ border g W).card + 2 * (S ∩ inside g W).card + 1 ≤ W.card := by
  have h0 : S ∩ star g v = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => hn ((vertex_iff hl).mpr h))
  rw [← shore_degrees hl,← add_sum_erase _ _ hv,h0,card_empty,zero_add]
  have h : (∑ u ∈ W.erase v, (S ∩ star g u).card) ≤ (W.erase v).card := by
    simpa using sum_le_sum (s := W.erase v) (g := fun _ => 1) (f := fun u => (S ∩ star g u).card)
      (fun u _ => hs.matching hl u)
  rw [card_erase_of_mem hv] at h
  have := card_pos.mpr (show W.Nonempty from ⟨v,hv⟩)
  omega

theorem single_full (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hs : Apart g 1 S) (hc : ((vertices g S)ᶜ ∩ W).card = 1) :
    5 ≤ (border (graph g (leftOver A S)) W).card := by
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  have h : v ∈ (vertices g S)ᶜ ∩ W := by simp [hv]
  obtain ⟨hn,hw⟩ := mem_inter.mp h
  have he := edges_left g hS W
  have hh := contacts_bound hl hs hw (mem_compl.mp hn)
  have hm := card_le_card (inter_subset_inter hS (Subset.rfl : border g W ⊆ _))
  have hpos := card_pos.mpr (show W.Nonempty from ⟨v,hw⟩)
  by_cases h₁ : W.card = 1
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h₁
    rw [one_border g,hg.degree,other_factor hg ha] at he
    rw [one_border g] at hh
    omega
  by_cases h₂ : W.card ≤ 5
  · have := short hg hl ht hpos h₂
    omega
  have hi : inside g W ⊆ star g v ∪ (S ∩ inside g W) := by
    intro e he
    by_cases he' : e ∈ star g v
    · exact mem_union_left _ he'
    have H {u} (hu : u ∈ W) (hne : u ≠ v) : u ∈ vertices g S := by
      by_contra hj
      have hu' := mem_inter.mpr ⟨mem_compl.mpr hj,hu⟩
      exact hne (mem_singleton.mp (hv ▸ hu'))
    obtain ⟨ha,hb⟩ := mem_inside.mp he
    rw [star_iff hl,not_or] at he'
    have h4 : FactorSwap.Girth g 4 := fun U hn h => ht U hn (by omega)
    exact mem_union_right _ (mem_inter.mpr ⟨hs.induced hl le_rfl h4
      (mem_inside.mpr ⟨H ha he'.1,H hb he'.2⟩),he⟩)
  have h' := (card_le_card hi).trans (card_union_le _ _)
  rw [hg.degree] at h'
  have := StableTrees.count hg hl W
  omega

#print axioms single_full

end
end RailBridge.SparseCuts
