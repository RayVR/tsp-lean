import TripleLines.Budget

/-!
# Shared labels on a four-edge cut

Each color pair meets the cut twice. Its labels on one side
extend to the new vertex. Each extra shared label gives a
credit of two, enough for both edges outside the pair.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P : Finset E} {S : Finset V}
variable {Y : Type} [DecidableEq Y] {f : V → Y} {X : Finset E}

def shared (S : Finset V) (f : V → Y) := S.image f ∩ Sᶜ.image f

omit [DecidableEq E] [Fintype V] in
theorem side_cut (g : E → V × V) (S : Finset V) :
    Paired.star (sideGraph g S) none = border g S := by
  rw [root_star]
  ext e
  by_cases h : (g e).1 ∈ S <;> by_cases h' : (g e).2 ∈ S <;> simp [h,h']

omit [Fintype V] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private theorem flat_part (r : S) (hf : Flat g X f) :
    Flat (interior (sideGraph g S) r) X (fun v => f v.val) := by
  intro e he
  by_cases h : (g e).1 ∈ S <;> by_cases h' : (g e).2 ∈ S <;>
    simp [Paired.interior,sideGraph,sideVertex,h,h',hf e he]

theorem side_label (r : S) (he : EvenState (sideGraph g S) X)
    (hX : (X ∩ Paired.star (sideGraph g S) none).card = 2) (hf : Flat g X f) :
    ∃ a : Option ↥S → Y, Flat (sideGraph g S) X a ∧ univ.image a = S.image f ∧
      (∀ v ∈ S, a (sideVertex S v) = f v) ∧ a none ∈ shared S f := by
  obtain ⟨w,hw⟩ := Flat.extend he hX (flat_part r hf)
  let a : Option ↥S → Y := Option.elim' (f w.val) fun v => f v.val
  have h (v) (hv : v ∈ S) : a (sideVertex S v) = f v := by simp [sideVertex,hv,a]
  refine ⟨a,hw,?_,h,mem_inter.mpr ⟨mem_image_of_mem _ w.property,?_⟩⟩
  · ext y
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_|v,rfl⟩
      · exact ⟨_,w.property,rfl⟩
      exact ⟨_,v.property,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨_,h v hv⟩
  rw [side_cut] at hX
  obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (X ∩ border g S).card by omega)
  obtain ⟨hx,hb⟩ := mem_inter.mp he'
  have heq : a (sideVertex S (g e).1) = a (sideVertex S (g e).2) := hw e hx
  by_cases h₁ : (g e).1 ∈ S
  · have h₂ : (g e).2 ∉ S := by simpa [h₁] using mem_border.mp hb
    rw [h _ h₁,side_none S h₂,hf e hx] at heq
    exact mem_image.mpr ⟨_,mem_compl.mpr h₂,heq⟩
  have h₂ : (g e).2 ∈ S := by simpa [h₁] using mem_border.mp hb
  rw [side_none S h₁,h _ h₂,← hf e hx] at heq
  exact mem_image.mpr ⟨_,mem_compl.mpr h₁,heq.symm⟩

def extra (g : E → V × V) (X : Finset E) (S : Finset V) (f : V → Y) :=
  if 1 < (shared S f).card then border g S \ X else ∅

theorem extra_bound (hg : (border g S).card = 4)
    (hx : (X ∩ border g S).card = 2) (f : V → Y) :
    (extra g X S f).card ≤ 2 * ((shared S f).card - 1) := by
  unfold extra
  split
  · have := card_sdiff_add_card_inter (border g S) X
    rw [inter_comm] at this
    omega
  simp

omit [DecidableEq E] in
theorem share_deficit (h : (shared S f).Nonempty) :
    deficit f + ((shared S f).card - 1) = (S.image f).card - 1 + ((Sᶜ.image f).card - 1) := by
  have hs := card_union_add_card_inter (S.image f) (Sᶜ.image f)
  rw [← image_union,union_compl] at hs
  have hh := card_pos.mpr h
  have ha := card_le_card (show shared S f ⊆ S.image f from inter_subset_left)
  have hb := card_le_card (show shared S f ⊆ Sᶜ.image f from inter_subset_right)
  unfold deficit
  unfold shared at *
  omega

#print axioms side_label
#print axioms share_deficit

theorem side_flat {a : Option ↥S → Y} (hx : Flat (sideGraph g S) X a)
    (ha : ∀ v ∈ S, a (sideVertex S v) = f v) (hs : a none ∈ shared S f)
    (hf : ∀ e, e ∈ X ∨ e ∉ P → f (g e).1 = f (g e).2)
    (e : E) (he : e ∉ P \ inside g Sᶜ) (hex : e ∉ extra g X S f) :
    a (sideGraph g S e).1 = a (sideGraph g S e).2 := by
  by_cases h : e ∈ X
  · exact hx e h
  by_cases hi : e ∈ inside g Sᶜ
  · obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
    simp [sideGraph,side_none S (mem_compl.mp h₁),side_none S (mem_compl.mp h₂)]
  have hh := hf e (.inr fun h => he (mem_sdiff.mpr ⟨h,hi⟩))
  have same (hb : e ∈ border g S) (y) (hy : y ∈ shared S f) : a none = y := by
    have hc : (shared S f).card ≤ 1 := le_of_not_gt fun ht =>
      hex (by rw [extra,if_pos ht]; exact mem_sdiff.mpr ⟨hb,h⟩)
    exact card_le_one.mp hc _ hs _ hy
  change a (sideVertex S (g e).1) = a (sideVertex S (g e).2)
  by_cases h₁ : (g e).1 ∈ S
  · rw [ha _ h₁]
    by_cases h₂ : (g e).2 ∈ S
    · rw [ha _ h₂,hh]
    rw [side_none S h₂]
    exact (same (by simp [h₁,h₂]) _ (mem_inter.mpr
      ⟨mem_image_of_mem _ h₁,mem_image.mpr ⟨_,mem_compl.mpr h₂,hh.symm⟩⟩)).symm
  have h₂ : (g e).2 ∈ S := by simpa [h₁] using hi
  rw [side_none S h₁,ha _ h₂]
  exact same (by simp [h₁,h₂]) _ (mem_inter.mpr
    ⟨mem_image_of_mem _ h₂,mem_image.mpr ⟨_,mem_compl.mpr h₁,hh⟩⟩)

#print axioms side_flat

end
end RailBridge.PairRank
