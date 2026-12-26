import BoundaryPrices.Internal
import Mathlib.Combinatorics.Hall.Basic

/-!
# Split conflicts on at most five internal edges

Any two eligible cuts with a union of at most five edges give the same vertex partition.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S X Y : Finset V} {T U : Finset E}

open scoped symmDiff

/-- A binary label splits the four majority ends into pairs. -/
def Separates (g : E → V × V) (S : Finset V) (T U : Finset E) (i : E) (X : Finset V) : Prop :=
  X ⊆ S ∧ (major T U i ∩ border g X).card = 2

variable {i j : E} {Z : Finset E}

theorem Triples.four (ht : Triples g S T U) (h3 : ThreeInside g S) (hi : i ∈ T ∪ U)
    (hf : Separates g S T U i X) : 4 ≤ (across g S X).card := by
  obtain ⟨hx,hc⟩ := hf
  have hn : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hc
    have hz : border g ∅ = ∅ := by ext; simp
    simp [hz] at hc
  have hs : (S \ X).Nonempty := by
    by_contra h
    have he := Subset.antisymm hx (not_not.mp (mt sdiff_nonempty.mpr h))
    have hh := major_subset hi
    rw [ht.total] at hh
    rw [he,inter_eq_left.mpr hh,major_card ht.left ht.right ht.disjoint] at hc
    contradiction
  have ha := h3 X hx hn hs
  exact lt_of_le_of_ne ha (fun h => ht.avoids X hx h.symm i hi hc)

private theorem nearby (h3 : ThreeInside g S) (hx : X ⊆ S) (hy : Y ⊆ S)
    (ha : 4 ≤ (across g S X).card) (hb : 4 ≤ (across g S Y).card)
    (hz : Z.card ≤ 5) (h1 : across g S X ⊆ Z) (h2 : across g S Y ⊆ Z) :
    Y = X ∨ Y = S \ X := by
  have hsub : X ∆ Y ⊆ S := by
    intro a h
    rcases mem_symmDiff.mp h with h|h
    · exact hx h.1
    exact hy h.1
  have hnear : (across g S (X ∆ Y)).card ≤ 2 := by
    have hsub' : across g S (X ∆ Y) ⊆ (Z \ across g S X) ∪ (Z \ across g S Y) := by
      intro e he
      have h : e ∈ across g S X ∆ across g S Y := by
        simp only [mem_across,mem_symmDiff] at he ⊢
        tauto
      rcases mem_symmDiff.mp h with h|h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h1 h.1,h.2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨h2 h.1,h.2⟩)
    have hh := (card_le_card hsub').trans (card_union_le _ _)
    rw [card_sdiff h1,card_sdiff h2] at hh
    omega
  rcases (X ∆ Y).eq_empty_or_nonempty with he|he
  · exact Or.inl (symmDiff_eq_bot.mp he).symm
  have hfull : S ⊆ X ∆ Y := by
    by_contra h
    have := h3 _ hsub he (sdiff_nonempty.mpr h)
    omega
  right
  ext a
  have hx' : a ∈ X → a ∈ S := fun h => hx h
  have hy' : a ∈ Y → a ∈ S := fun h => hy h
  have hf : a ∈ S → a ∈ X ∆ Y := fun h => hfull h
  simp only [mem_symmDiff,mem_sdiff] at hf ⊢
  tauto

private theorem flip_split (ht : Triples g S T U) (hi : i ∈ T ∪ U) (hx : X ⊆ S)
    (he : Separates g S T U i (S \ X)) : (major T U i ∩ border g X).card = 2 := by
  have hm := major_subset hi
  rw [ht.total] at hm
  have hf : major T U i ∩ border g (S \ X) = major T U i \ border g X := by
    ext k
    by_cases hk : k ∈ major T U i
    · have hh := hm hk
      have hp := (port_side hh (Subset.refl S)).mpr hh
      simp only [mem_sdiff,mem_inter,hk,true_and,← port_side hh hx,
        ← port_side hh (sdiff_subset : S \ X ⊆ S),hp]
    simp [hk]
  have hm' := he.2
  rw [hf] at hm'
  have hz := card_sdiff_add_card_inter (major T U i) (border g X)
  rw [major_card ht.left ht.right ht.disjoint] at hz
  omega

/-- At most four indices can have a split with all exits in a common set
of at most five edges. Each such split has at least four exits. -/
theorem Triples.small (ht : Triples g S T U) (h3 : ThreeInside g S)
    (hi : i ∈ T ∪ U) (hx : Separates g S T U i X)
    (hz : Z.card ≤ 5) (h1 : across g S X ⊆ Z)
    (hj : j ∈ T ∪ U) (hy : Separates g S T U j Y) (h2 : across g S Y ⊆ Z) :
    (major T U j ∩ border g X).card = 2 := by
  rcases nearby h3 hx.1 hy.1 (ht.four h3 hi hx) (ht.four h3 hj hy) hz h1 h2 with rfl|rfl
  · exact hy.2
  exact flip_split ht hj hx.1 hy

#print axioms Triples.four
#print axioms Triples.small

/-- Hall's condition for indices whose split has all its exits in Z. -/
theorem Triples.demand (ht : Triples g S T U) (h3 : ThreeInside g S)
    {F : Finset E} (hs : F ⊆ T ∪ U)
    (h : ∀ i ∈ F, ∃ X, Separates g S T U i X ∧ across g S X ⊆ Z) :
    F.card ≤ Z.card := by
  rcases le_or_gt 6 Z.card with hz|hz
  · have hc := card_le_card hs
    rw [card_union_of_disjoint ht.disjoint,ht.left,ht.right] at hc
    exact hc.trans hz
  rcases F.eq_empty_or_nonempty with hF|⟨i,hi⟩
  · simp [hF]
  obtain ⟨X,hx,h1⟩ := h i hi
  have hh : F ⊆ (T ∪ U).filter fun j => (major T U j ∩ border g X).card = 2 := by
    intro j hj
    obtain ⟨Y,hy,h2⟩ := h j hj
    exact mem_filter.mpr ⟨hs hj,ht.small h3 (hs hi) hx (by omega) h1 (hs hj) hy h2⟩
  exact (card_le_card hh).trans ((major_four ht.left ht.right ht.disjoint _).trans
    ((ht.four h3 (hs hi) hx).trans (card_le_card h1)))

/-- One different edge for each index with a specified split. -/
theorem Triples.distinct (ht : Triples g S T U) (h3 : ThreeInside g S)
    {I : Type} (a : I → E) (hinj : Function.Injective a) (ha : ∀ i, a i ∈ T ∪ U)
    (A : I → Finset V) (hs : ∀ i, Separates g S T U (a i) (A i)) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ across g S (A i) := by
  classical
  apply (all_card_le_biUnion_card_iff_exists_injective (fun i => across g S (A i))).mp
  intro P
  rw [← card_image_of_injective P hinj]
  apply ht.demand h3
  · exact image_subset_iff.mpr fun i _ => ha i
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact ⟨A i,hs i,fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩⟩

#print axioms Triples.demand
#print axioms Triples.distinct

end
end RailBridge.ShorePrice
