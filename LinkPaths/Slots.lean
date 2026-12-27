import LinkPaths.Double
import Mathlib.Data.Finset.Sum

/-!
# All colors on two parts

The two parts of a set have at most k links each. If the total
reaches k, require all colors on the set. Add one new group for
the empty positions of those two parts.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E J K : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {k : ℕ} {A : J × Bool → Finset E} {Z : K → Finset E}

/-- Each part and each external group has distinct colors.
Each pair of parts of total size at least k uses all colors. -/
theorem fill_slots (hk : 0 < k)
    (ha : ∀ i, (A i).card ≤ k) (hz : ∀ j, (Z j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (he : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ c : E → Fin k, (∀ i, Set.InjOn c (A i)) ∧ (∀ j, Set.InjOn c (Z j)) ∧
      ∀ j, k ≤ (A (j,false)).card + (A (j,true)).card →
        (A (j,false) ∪ A (j,true)).image c = univ := by
  classical
  let n (j : J) := (A (j,false)).card + (A (j,true)).card
  let W := (J × Bool) × Fin k
  have aux (i : J × Bool) : ∃ D : Finset W,
      D.card = (if k ≤ n i.1 then k - (A i).card else 0) ∧ ∀ e ∈ D, e.1 = i := by
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
      (n := if k ≤ n i.1 then k - (A i).card else 0) (by simp; split <;> omega)
    refine ⟨S.image (Prod.mk i),?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),hs]
    intro e he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    rfl
  choose D hc ht using aux
  let L i := (A i).disjSum (D i)
  let R : K ⊕ J → Finset (E ⊕ W) := Sum.elim
    (fun v => (Z v).disjSum ∅) (fun j => (∅ : Finset E).disjSum (D (j,false) ∪ D (j,true)))
  have hl (i) : (L i).card ≤ k := by
    unfold L
    rw [card_disjSum,hc]
    have := ha i
    split <;> omega
  have hr : ∀ v, (R v).card ≤ k := by
    rintro (v|j)
    · simpa [R] using hz v
    simp only [R,Sum.elim_inr,card_disjSum,card_empty,zero_add]
    apply (card_union_le _ _).trans
    have h₁ := ha (j,false)
    have h₂ := ha (j,true)
    rw [hc,hc]
    simp only [n]
    split <;> omega
  have h₁ : ∀ i j, ∀ e ∈ L i, e ∈ L j → i = j := by
    rintro i j (e|u) hi hj
    · exact hd i j e (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
    exact (ht i u (inr_mem_disjSum.mp hi)).symm.trans (ht j u (inr_mem_disjSum.mp hj))
  have hdummy (j : J) (u : W) (h : Sum.inr u ∈ R (.inr j)) : u.1.1 = j := by
    rcases mem_union.mp (inr_mem_disjSum.mp h) with hu|hu <;> rw [ht _ _ hu]
  have h₂ : ∀ i j, ∀ e ∈ R i, e ∈ R j → i = j := by
    rintro (i|i) (j|j) (e|u) hi hj
    · exact congrArg Sum.inl (he _ _ e (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj))
    all_goals first | exact congrArg Sum.inr ((hdummy _ _ hi).symm.trans (hdummy _ _ hj)) |
      simp [R] at hi hj
  obtain ⟨c,hL,hR⟩ := two_families hk hl hr h₁ h₂
  refine ⟨c ∘ Sum.inl,?_,?_,?_⟩
  · exact fun i e u f v h => Sum.inl.inj
      (hL i (inl_mem_disjSum.mpr u) (inl_mem_disjSum.mpr v) h)
  · exact fun j e u f v h => Sum.inl.inj
      (hR (.inl j) (inl_mem_disjSum.mpr u) (inl_mem_disjSum.mpr v) h)
  intro j hn
  apply eq_univ_of_forall
  intro r
  refine Classical.byContradiction fun hm => ?_
  have missing (b : Bool) : ∃ u ∈ D (j,b), c (.inr u) = r := by
    have hs : (L (j,b)).image c = univ := by
      apply eq_univ_of_card
      unfold L
      rw [card_image_of_injOn (hL _),card_disjSum,hc,if_pos (show k ≤ n j from hn)]
      simpa using Nat.add_sub_of_le (ha (j,b))
    obtain ⟨e,hu,hv⟩ := mem_image.mp (hs.symm ▸ mem_univ r : r ∈ (L (j,b)).image c)
    cases e with
    | inr u => exact ⟨u,inr_mem_disjSum.mp hu,hv⟩
    | inl e =>
      refine (hm (mem_image.mpr ⟨e,?_,hv⟩)).elim
      cases b
      · exact mem_union_left _ (inl_mem_disjSum.mp hu)
      exact mem_union_right _ (inl_mem_disjSum.mp hu)
  obtain ⟨u,hu,he⟩ := missing false
  obtain ⟨v,hv,hf⟩ := missing true
  have ht' := hR (.inr j) (inr_mem_disjSum.mpr (mem_union_left _ hu))
    (inr_mem_disjSum.mpr (mem_union_right _ hv)) (he.trans hf.symm)
  obtain rfl := Sum.inr.inj ht'
  have := (ht _ _ hu).symm.trans (ht _ _ hv)
  simp at this

#print axioms fill_slots

end
end RailBridge.Precolor
