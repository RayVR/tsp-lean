import SparseCuts.Split
import SparseCuts.Pieces

/-!
# Insert one more edge outside the excluded balls

A component that does not touch the new ends retains its old cut.
A component that touches them lies in the region. Every neighbor of
that component avoids all previous ends. The cut estimate for one
deleted pair therefore suffices.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem old_cut (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : ¬ (zone g 1 e ∩ W).Nonempty) :
    across g C W ⊆ across g (C \ zone g 0 e) W := by
  intro a ha
  obtain ⟨hx,hy,hb⟩ := mem_across.mp ha
  have h (hu : a ∈ ball g 1 e) : False := by
    have hv := ends_mem (g := g) hu
    exact hb (iff_of_false (fun h => hn ⟨_,mem_inter.mpr ⟨hv.1,h⟩⟩)
      (fun h => hn ⟨_,mem_inter.mpr ⟨hv.2,h⟩⟩))
  exact mem_across.mpr ⟨mem_sdiff.mpr ⟨hx,fun hv => h (reach hl hv (star_left hl _))⟩,
    mem_sdiff.mpr ⟨hy,fun hv => h (reach hl hv (star_right hl _))⟩,hb⟩

theorem fresh_cut (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : W ⊆ zone g t e) (hc : zone g (t+1) e ⊆ C) :
    across g (zone g 0 e)ᶜ W ⊆ across g (C \ zone g 0 e) W := by
  intro a ha
  obtain ⟨hx,hy,hb⟩ := mem_across.mp ha
  have h : a ∈ ball g (t+1) e := by
    by_cases hw : (g a).1 ∈ W
    · exact reach hl (hs hw) (star_left hl _)
    exact reach hl (hs (by_contra fun hh => hb (iff_of_false hw hh))) (star_right hl _)
  have hv := ends_mem (g := g) h
  exact mem_across.mpr ⟨mem_sdiff.mpr ⟨hc hv.1,mem_compl.mp hx⟩,
    mem_sdiff.mpr ⟨hc hv.2,mem_compl.mp hy⟩,hb⟩

theorem keep_small (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10)
    (hs : Strong g C) (hc : zone g (t+1) e ⊆ C) (hj : zone g t e ⊆ J)
    (hu : U ⊆ C \ zone g 0 e) (hm : (J ∩ U).card < t)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (h₁ : k ≤ U.card) (h₂ : k ≤ ((C \ zone g 0 e) \ U).card) :
    2*k+1 ≤ (across g (C \ zone g 0 e) U).card := by
  apply pieces hk hk' h₁
  intro W hW hj' i hi hi' hcard
  have h' := hW.trans hu
  have hv := ((hi'.trans h₂).trans (card_le_card (sdiff_subset_sdiff Subset.rfl hW)))
  by_cases h : (zone g 1 e ∩ W).Nonempty
  · have hu' := through hl hj' h
      ((card_le_card (inter_subset_inter Subset.rfl hW)).trans_lt hm) hj
    obtain ⟨hz,hb⟩ := ends hg hl e
    refine le_trans (at_pair hg hl ht hw hi (hi'.trans hk') hz hb ?_ hcard ?_)
      (card_le_card (fresh_cut hl hu' hc))
    · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (h' h)).2
    exact hv.trans (card_le_card (fun _ h => mem_compl.mpr fun hn =>
      (mem_union.mp hn).elim (mem_sdiff.mp h).2 (mem_sdiff.mp (mem_sdiff.mp h).1).2))
  exact (hs W (h'.trans sdiff_subset) i hi (hi'.trans hk') hcard
    (hv.trans (card_le_card (sdiff_subset_sdiff sdiff_subset Subset.rfl)))).trans
      (card_le_card (old_cut hl h))

theorem keep (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10)
    (hs : Strong g C) (hc : zone g (t+1) e ⊆ C) (hj : zone g t e ⊆ J)
    (hp : ∀ e, e ∉ P → e ∈ inside g C) (hJ : SmallSide g t P J) :
    Strong g (C \ zone g 0 e) := by
  intro U hu k hk hk' h₁ h₂
  by_contra! hn
  have h := small hu hp (by omega) (ends hg hl e).2 hJ
  rcases h with h|h
  · exact absurd (keep_small hg hl ht hw hs hc hj hu h hk hk' h₁ h₂) (not_le_of_gt hn)
  have hv : U ⊆ (C \ zone g 0 e) \ ((C \ zone g 0 e) \ U) :=
    fun _ h => mem_sdiff.mpr ⟨hu h,fun h' => (mem_sdiff.mp h').2 h⟩
  have he := keep_small hg hl ht hw hs hc hj sdiff_subset h hk hk' h₂ (h₁.trans (card_le_card hv))
  rw [across_flip] at he
  omega

#print axioms keep

end
end RailBridge.SparseCuts
