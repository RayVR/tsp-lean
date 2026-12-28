import StableTrees.Packing
import ComponentBorders
import FactorBridges.Residual

/-!
# A small cut reduces to one connector

Choose a component of the smaller shore that contains a specified vertex.
Its boundary is a subset of the original boundary.
Each exit that avoids the connectors has a copy in the core.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

theorem away_from (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : e ∉ S.biUnion (near g)) :
    e ∉ S ∧ e ∈ inside g (vertices g S)ᶜ := by
  have h {v} (hv : e ∈ star g v) : v ∉ vertices g S := by
    intro hm
    obtain ⟨f,hf⟩ := (vertex_iff hl).mp hm
    exact he (mem_biUnion.mpr ⟨f,(mem_inter.mp hf).1,
      (near_iff hl).mpr ⟨v,(mem_inter.mp hf).2,hv⟩⟩)
  exact ⟨fun ha => h (star_left hl _) (ends_mem ha).1,
    mem_inside.mpr ⟨mem_compl.mpr (h (star_left hl _)),mem_compl.mpr (h (star_right hl _))⟩⟩

omit [Fintype V] [DecidableEq E] in
@[simp] theorem copy_border {m : E → ℕ} {x : Σ e, Fin (m e)} :
    x ∈ border (graph g m) W ↔ x.1 ∈ border g W := by simp [graph]

theorem unaffected (hl : ∀ e, (g e).1 ≠ (g e).2) (hd : (vertices g S)ᶜ ⊆ D)
    (A : Finset E) (W : Finset V) :
    (border g W \ S.biUnion (near g)).card ≤
      (across (graph g (leftOver A S)) D W).card := by
  refine le_trans (card_le_card (t := (across (graph g (leftOver A S)) D W).image
    Sigma.fst) ?_) card_image_le
  intro e he
  obtain ⟨h,h'⟩ := mem_sdiff.mp he
  obtain ⟨ha,hb⟩ := away_from hl h'
  have hp : 0 < leftOver A S e := by unfold leftOver; split_ifs <;> omega
  exact mem_image.mpr ⟨⟨e,0,hp⟩,mem_inter.mpr
    ⟨mem_inside.mpr ⟨hd (mem_inside.mp hb).1,hd (mem_inside.mp hb).2⟩,copy_border.mpr h⟩,rfl⟩

omit [Fintype V] in
theorem component (g : E → V × V) {u : V} (hu : u ∈ W) :
    ∃ U ⊆ W, u ∈ U ∧ Joins g univ U ∧ border g U ⊆ border g W := by
  let P := clusters g univ W
  obtain ⟨_,hsub,hj,hd⟩ := mem_clusters.mp (P.part_mem.mpr hu)
  refine ⟨P.part u,hsub,P.mem_part_self.mpr hu,hj,?_⟩
  intro e he
  refine mem_border.mpr fun h => disjoint_left.mp hd (mem_univ e) (mem_across.mpr ?_)
  have hne := mem_border.mp he
  have h₁ : (g e).1 ∈ W := by
    by_contra hn
    exact hne (iff_of_false (fun h => hn (hsub h)) (fun h' => hn (h.mpr (hsub h'))))
  exact ⟨h₁,h.mp h₁,hne⟩

theorem small_shore (g : E → V × V) (hd : C ⊆ D) (hw : W ⊆ D)
    (hu : (C ∩ W).Nonempty) (hv : ¬ C ⊆ W) (m : E → ℕ) :
    ∃ U ⊆ D, (C ∩ U).Nonempty ∧ ¬ C ⊆ U ∧ U.card ≤ Uᶜ.card ∧
      U.card ≤ (D \ U).card ∧ Joins g univ U ∧
      across (graph g m) D U ⊆ across (graph g m) D W := by
  have hm : ∃ B ⊆ D, (C ∩ B).Nonempty ∧ ¬ C ⊆ B ∧ B.card ≤ (D \ B).card ∧
      across (graph g m) D B = across (graph g m) D W := by
    by_cases h : W.card ≤ (D \ W).card
    · exact ⟨W,hw,hu,hv,h,rfl⟩
    obtain ⟨u,hu₁,hw'⟩ := not_subset.mp hv
    obtain ⟨v,hv⟩ := hu
    refine ⟨D \ W,sdiff_subset,⟨u,mem_inter.mpr ⟨hu₁,mem_sdiff.mpr ⟨hd hu₁,hw'⟩⟩⟩,?_,?_,across_flip⟩
    · exact fun h' => (mem_sdiff.mp (h' (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
    have hs : W ⊆ D \ (D \ W) := fun x hx =>
      mem_sdiff.mpr ⟨hw hx,fun h' => (mem_sdiff.mp h').2 hx⟩
    exact (le_of_not_ge h).trans (card_le_card hs)
  obtain ⟨B,hB,⟨u,hu⟩,hn,hc,heq⟩ := hm
  obtain ⟨U,hU,hu',hj,he⟩ := component g (mem_inter.mp hu).2
  have ha : U.card ≤ (D \ U).card :=
    (card_le_card hU).trans (hc.trans (card_le_card (sdiff_subset_sdiff Subset.rfl hU)))
  refine ⟨U,hU.trans hB,⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,hu'⟩⟩,
    fun h' => hn (h'.trans hU),ha.trans (card_le_card ?_),ha,hj,?_⟩
  · exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  rw [← heq]
  exact inter_subset_inter Subset.rfl (fun e h =>
    copy_border.mpr (he (copy_border.mp h)))

#print axioms small_shore

end
end RailBridge.StableTrees
