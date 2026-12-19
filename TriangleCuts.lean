import CubicCuts
import PortDeletion

/-!
# The two cut conditions for a triangle expansion

The cubic graph has one vertex for each triangle. Its edges are the rails.
A cut of this graph colors ports and keeps each triangle together.
A cut of the line graph colors rails.
-/

namespace RailBridge.Subdivision

open Finset

/-- Two edges on each cubic cut are equivalent to four on each line graph cut. -/
theorem triangle_cut_iff {I : Type} [Fintype I]
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) :
    (∀ f : I × Bool → Bool, PathSubtour.Nonconstant f → (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) ↔
    (∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) := by
  classical
  constructor
  · intro h2 g hg
    rw [minority_count R g htri]
    let f := majority R g
    let M := univ.filter fun p : I × Bool => g p.1 ≠ f p
    change 4 ≤ 2 * M.card
    by_contra! h
    have h1 : M.card ≤ 1 := by omega
    have hex (i) : ∃ p, f p = g i := by
      by_cases hi : g i = f (i,false)
      · exact ⟨_,hi.symm⟩
      refine ⟨(i,true), ?_⟩
      by_contra hn
      have he := card_le_one.mp h1 (i,false) (mem_filter.mpr ⟨mem_univ _,hi⟩)
        (i,true) (mem_filter.mpr ⟨mem_univ _,Ne.symm hn⟩)
      cases he
    obtain ⟨a,b,hab⟩ := hg
    obtain ⟨u,hu⟩ := hex a
    obtain ⟨v,hv⟩ := hex b
    have hcut := h2 f ⟨u,v,by rwa [hu,hv]⟩ (majority_rotate R g htri)
    have hsub : (univ.filter fun i => f (i,false) ≠ f (i,true)) ⊆ M.image Prod.fst := by
      intro i hi
      by_cases hif : g i = f (i,false)
      · have hn : g i ≠ f (i,true) := by rw [hif]; exact (mem_filter.mp hi).2
        exact mem_image.mpr ⟨(i,true),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
      exact mem_image.mpr ⟨(i,false),mem_filter.mpr ⟨mem_univ _,hif⟩,rfl⟩
    exact absurd (hcut.trans ((card_le_card hsub).trans (card_image_le.trans h1))) (by decide)
  intro h4 f hf hfix
  let S := univ.filter fun i => f (i,false) ≠ f (i,true)
  obtain ⟨p,q,hpq⟩ := hf
  by_contra! h
  have h1 : S.card ≤ 1 := by simpa only [Nat.lt_succ_iff] using h
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ∈ S, j = i := by
    by_cases hS : S.Nonempty
    · obtain ⟨i,hi⟩ := hS
      exact ⟨i, fun j hj => card_le_one.mp h1 _ hj _ hi⟩
    exact ⟨p.1,fun j hj => (hS ⟨j,hj⟩).elim⟩
  apply hpq
  apply connected_except_port R hR h4 (i,false) f _ (fun u _ _ => hfix u)
    (.inl (hfix _)) p q
  intro j hj
  exact not_ne_iff.mp fun hn => hj (hi j (mem_filter.mpr ⟨mem_univ _,hn⟩))

#print axioms triangle_cut_iff

end RailBridge.Subdivision
