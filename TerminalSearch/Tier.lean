import TerminalSearch.Recursion
import FirstTour

/-!
# A search on one price level
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


/-- Removal of W leaves a connected set and at most one new part for each vertex of W. -/
theorem parts_after_tier (hT : T ⊆ Q) (hQ : Q ⊆ inside g U)
    (hTW : T ⊆ inside g (U \ W)) (hj : Joins g T (U \ W)) :
    (clusters g T univ).parts.card ≤ (clusters g Q univ).parts.card + W.card := by
  let p := clusters g Q univ
  let t := clusters g T univ
  have hsub : t.parts ⊆ (p.parts.image (fun A => A \ W)) ∪ W.image t.part := by
    intro C hc
    obtain ⟨v,hv⟩ := t.nonempty_of_mem_parts hc
    have heq := t.part_eq_of_mem hc hv
    by_cases hvW : v ∈ W
    · exact mem_union_right _ (mem_image.mpr ⟨v,hvW,heq⟩)
    have hpath (a b : V) (ha : a ∈ U \ W) (hb : b ∈ U \ W) :
        (paths g T univ).r a b :=
      fun f hf => hj a ha b hb f fun e he =>
        hf e (mem_inter.mpr ⟨(mem_inter.mp he).1,by simp⟩)
    have hnone (a : V) (ha : a ∉ U) (b : V) (h : (paths g Q univ).r a b) :
        b = a := by
      have hx := h (fun x => decide (x = a)) (fun e he => by
        have hh := mem_inside.mp (hQ (mem_inter.mp he).1)
        have h₁ : (g e).1 ≠ a := fun h' => ha (h' ▸ hh.1)
        have h₂ : (g e).2 ≠ a := fun h' => ha (h' ▸ hh.2)
        simp [h₁,h₂])
      simpa using hx
    have htr {a b : V} (h : (paths g T univ).r a b) : (paths g Q univ).r a b :=
      fun f hf => h f fun e he => hf e
        (mem_inter.mpr ⟨hT (mem_inter.mp he).1,(mem_inter.mp he).2⟩)
    refine mem_union_left _ (mem_image.mpr ⟨p.part v,p.part_mem.mpr (mem_univ _),?_⟩)
    rw [← heq]
    ext a
    simp only [p,t,mem_sdiff,mem_part,mem_univ,true_and]
    constructor
    · rintro ⟨h,ha⟩
      by_cases hvu : v ∈ U
      · by_cases hau : a ∈ U
        · exact hpath v a (mem_sdiff.mpr ⟨hvu,hvW⟩) (mem_sdiff.mpr ⟨hau,ha⟩)
        exact (hau ((hnone a hau v ((paths g Q univ).symm h)) ▸ hvu)).elim
      rw [hnone v hvu a h]
    intro h
    refine ⟨htr h,?_⟩
    intro ha
    have hn := h (fun x => decide (x = a)) (fun e he => by
      have ht := mem_inside.mp (hTW (mem_inter.mp he).1)
      have h₁ : (g e).1 ≠ a := fun h' => (mem_sdiff.mp ht.1).2 (h'.symm ▸ ha)
      have h₂ : (g e).2 ≠ a := fun h' => (mem_sdiff.mp ht.2).2 (h'.symm ▸ ha)
      simp [h₁,h₂])
    simp [show v ≠ a from fun h' => hvW (h'.symm ▸ ha)] at hn

  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

#print axioms parts_after_tier


omit [Fintype V] in
theorem erase_contacts (hl : ∀ e, (g e).1 ≠ (g e).2) (P : Finset E) (U W : Finset V) :
    (P ∩ inside g U) \ contacts g W = P ∩ inside g (U \ W) := by
  ext e
  simp only [mem_sdiff,mem_inter,mem_inside,mem_contacts,hl,true_and]
  tauto

/-- Each component in the removed level has a link to the rest of the current graph. -/
theorem tier_search (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : W ⊂ U) (hj : Joins g P U) :
    let Q := P ∩ inside g U
    let T := P ∩ inside g (U \ W)
    ∃ b, SearchStep g Q T W ∅ ∅ b ∧ 2*b ≤ (Q ∩ border g W).card := by
  intro Q T
  let parts := (clusters g Q W).parts
  let t := allowance g Q ∅
  refine ⟨∑ C ∈ parts, t C,?_,(sum_allowance g Q ∅ parts).trans (sum_part_border g Q W)⟩
  rw [show T = Q \ contacts g W from (erase_contacts hl P U W).symm]
  apply search_parts
  intro C hC D hD hd
  obtain ⟨hn,hs,hc,_⟩ := mem_clusters.mp hC
  have hcut (Y) (hy : Y ⊆ C) (hyn : Y.Nonempty) : 4 ≤ (border g Y).card := by
    obtain ⟨x,hx⟩ := hyn
    obtain ⟨y,_,hny⟩ := exists_of_ssubset hw
    have hny' : y ∉ Y := fun h => hny (hs (hy h))
    rw [card_border_eq_boundary]
    exact hg.cuts _ ⟨x,y,by simp [hx,hny']⟩
  have hcontact : 0 < (Q ∩ border g C).card := by
    have hs' : C ⊂ U := ⟨hs.trans hw.1,fun h => hw.2 (h.trans hs)⟩
    obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp (joins_iff_cut.mp hj C hn hs')
    have h := mem_inter.mp (show e ∈ inside g U ∩ border g C from he')
    exact card_pos.mpr ⟨e,mem_inter.mpr ⟨mem_inter.mpr ⟨he,h.1⟩,h.2⟩⟩
  have h0 : (D ∩ border g C).card = 0 → ((border g C \ D) ∩ (∅ : Finset E)).Nonempty := by
    rw [border_agree hD hd]
    exact fun heq => (hcontact.ne' heq).elim
  exact (terminal_component hn (fun i _ => hg.degree i) hcut (joins_agree hc hd) h0).weaken
    Subset.rfl Subset.rfl Subset.rfl (allowance_mono hD hd)

#print axioms erase_contacts
#print axioms tier_search

end
end RailBridge.Paired
