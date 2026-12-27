import PortStars.Core

/-!
# Prices at cities outside the core

Suppose a city has at least three edges to the core. A new label there
requires all these edges to be paid. The row has degree zero there.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A B Z U : Finset V} {x y : E → Bool} {z : V → Bool}
    {v : V} {e : E}
    {Y : Type} [DecidableEq Y] {p : Fin 3 → E → Bool}

def spokes (g : E → V × V) (S : Finset V) (v : V) := star g v ∩ border g S

theorem spoke_ends (hv : v ∉ S) (he : e ∈ spokes g S v) :
    ((g e).1 = v ∧ (g e).2 ∈ S) ∨ ((g e).2 = v ∧ (g e).1 ∈ S) := by
  obtain ⟨hs,hb⟩ := mem_inter.mp he
  have h := mem_border.mp hb
  rcases (star_ends.mp hs).2 with hh|hh <;> rw [hh] at h ⊢ <;> tauto

theorem spokes_disjoint {W : Finset V} (hw : ∀ v ∈ W, v ∉ S) (g : E → V × V) :
    (↑W : Set V).PairwiseDisjoint (spokes g S) := by
  intro v hv u hu hne
  refine disjoint_left.mpr fun e he he' => ?_
  have hv' := hw v hv
  have hu' := hw u hu
  rcases spoke_ends hv' he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases spoke_ends hu' he' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact hne (h₁.symm.trans h₃)
  · exact hu' (h₃ ▸ h₂)
  · exact hu' (h₃ ▸ h₂)
  exact hne (h₁.symm.trans h₃)

theorem spokes_inside (hs : S ⊆ B) (hv : v ∈ B \ S) :
    spokes g S v ⊆ inside g B := by
  intro e he
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hv
  rw [mem_inside]
  rcases spoke_ends hn he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁]
  · exact ⟨hh,hs h₂⟩
  exact ⟨hs h₂,hh⟩

private theorem price_spokes (hs : S ⊆ B)
    (h₃ : ∀ v ∈ B \ S, 3 ≤ (spokes g S v).card)
    (P : Finset E) (W : Finset V) (hw : W ⊆ B \ S)
    (hp : ∀ v ∈ W, spokes g S v ⊆ P) :
    (inside g S ∩ P).card + 3 * W.card ≤ (inside g B ∩ P).card := by
  let A := W.biUnion (spokes g S)
  have hdis : Disjoint (inside g S ∩ P) A := by
    refine disjoint_left.mpr fun e he ha => ?_
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp ha
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).1
    exact mem_border.mp (mem_inter.mp hv).2 (iff_of_true h₁ h₂)
  have hsub : (inside g S ∩ P) ∪ A ⊆ inside g B ∩ P := by
    apply union_subset
    · refine inter_subset_inter ?_ (Subset.refl _)
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_inside.mp he
      exact mem_inside.mpr ⟨hs h₁,hs h₂⟩
    refine biUnion_subset.mpr fun v hv e he =>
      mem_inter.mpr ⟨spokes_inside hs (hw hv) he,hp v hv he⟩
  have ha : 3 * W.card ≤ A.card := by
    rw [show A = W.biUnion (spokes g S) from rfl,
      card_biUnion (spokes_disjoint (fun v hv => (mem_sdiff.mp (hw hv)).2) g)]
    simpa [mul_comm] using sum_le_sum (s := W) fun v hv => h₃ v (hw hv)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hc
  omega

private theorem new_label (hg : Quartic g) (hs : S ⊆ B) (hv : v ∈ B \ S)
    (h₃ : 3 ≤ (spokes g S v).card) {b : Bool}
    (hd : Even (star g v ∩ color y b).card)
    {P : Finset E} {f : V → Y}
    (hf : ∀ e ∈ inside g B, e ∈ color y b ∨ e ∉ P → f (g e).1 = f (g e).2)
    (hn : f v ∉ S.image f) :
    spokes g S v ⊆ P ∧ (star g v ∩ color y b).card = 0 := by
  have h (e) (he : e ∈ spokes g S v) : ¬ (e ∈ color y b ∨ e ∉ P) := by
    intro h
    have hh := hf _ (spokes_inside hs hv he) h
    rcases spoke_ends (mem_sdiff.mp hv).2 he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁] at hh
      exact hn (mem_image.mpr ⟨_,h₂,hh.symm⟩)
    rw [h₁] at hh
    exact hn (mem_image.mpr ⟨_,h₂,hh⟩)
  refine ⟨fun e he => Classical.byContradiction fun h' => h e he (.inr h'),?_⟩
  have hw : spokes g S v ⊆ star g v \ color y b := fun e he =>
    mem_sdiff.mpr ⟨(mem_inter.mp he).1,fun h' => h e he (.inl h')⟩
  have := h₃.trans (card_le_card hw)
  have := card_sdiff_add_card_inter (star g v) (color y b)
  have := hg.degree v
  obtain ⟨k,hk⟩ := hd
  omega

/-- The same set of paid edges must cover all six extensions.
Each city outside the core may have degree zero in at most one row. -/
theorem spoke_price (hg : Quartic g) (hs : S ⊆ B) (hn : S.Nonempty)
    (hsep : Separated g S)
    (h₃ : ∀ v ∈ B \ S, 3 ≤ (spokes g S v).card)
    (hc : ∀ j, ∀ v ∈ S, (star g v ∩ color (p j) true).card = 2)
    (he : ∀ i : Fin 3 × Bool, ∀ v ∈ B \ S, Even (star g v ∩ color (p i.1) i.2).card)
    (hu : ∀ v ∈ B \ S, ∀ i j : Fin 3 × Bool,
      (star g v ∩ color (p i.1) i.2).card = 0 →
      (star g v ∩ color (p j.1) j.2).card = 0 → i = j)
    (P : Finset E) (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i e, e ∈ inside g B → e ∈ color (p i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) :
    2 * (∑ i, ((B.image (f i)).card - 1)) ≤ (inside g B ∩ P).card - 1 := by
  let W i := (B \ S).filter fun v => f i v ∉ S.image (f i)
  have hsub (i) : W i ⊆ B \ S := filter_subset _ _
  have hw (i) (v) (hv : v ∈ W i) :
      spokes g S v ⊆ P ∧ (star g v ∩ color (p i.1) i.2).card = 0 :=
    new_label hg hs (hsub _ hv) (h₃ v (hsub _ hv)) (he i v (hsub _ hv)) (hf i)
      (mem_filter.mp hv).2
  have hd : (↑(univ : Finset (Fin 3 × Bool)) : Set (Fin 3 × Bool)).PairwiseDisjoint W := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun v hi hj =>
      hne (hu v (hsub _ hi) i j (hw _ _ hi).2 (hw _ _ hj).2)
  have ha : (inside g S ∩ P).card + 3 * (∑ i, (W i).card) ≤ (inside g B ∩ P).card := by
    rw [← card_biUnion hd]
    refine price_spokes hs h₃ P _ (biUnion_subset.mpr fun i _ => hsub i) ?_
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (hw i v hi).1
  have hlabel (i) :
      (B.image (f i)).card - 1 ≤ (S.image (f i)).card - 1 + (W i).card := by
    have hi : B.image (f i) ⊆ S.image (f i) ∪ (W i).image (f i) := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      by_cases h : f i v ∈ S.image (f i)
      · exact mem_union_left _ h
      have hv' : v ∉ S := fun h' => h (mem_image_of_mem _ h')
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hv'⟩,h⟩))
    have := (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    omega
  have hcore := core_price hg hsep hn hc P f (fun i e hi =>
    hf i e (mem_inside.mpr ⟨hs (mem_inside.mp hi).1,hs (mem_inside.mp hi).2⟩))
  have hsum := sum_le_sum (s := univ) fun i _ => hlabel i
  rw [sum_add_distrib] at hsum
  omega

#print axioms spoke_price

end
end RailBridge.SixBlock
