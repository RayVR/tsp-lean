import CapTriangleCuts
import CapSeparation

/-!
# Cuts that keep each triangle on one side

If each label belongs to a triangle, a side with at most three labels has
six edges to the other side. It contains two exposed labels of the same triangle.
-/

namespace RailBridge.Subdivision.LineCore
open Finset RailBridge.Paired
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

private theorem large_side (hR : ∀ p, p.1 ≠ (R p).1)
    (h6 : SixCuts (fun p => (p.1,(R p).1)))
    (ht : ∀ i, ∃ b, R (R (R (i,b))) = (i,b))
    {f : I → Bool} (hn : PathSubtour.Nonconstant f)
    (hi : ∀ p, R (R (R p)) = p → f p.1 = f (R p).1)
    (he : ∀ p, R (R (R p)) = p → Exposed R f p.1 → ¬ Exposed R f (R p).1)
    (d : Bool) : 4 ≤ (univ.filter fun i => f i = d).card := by
  choose b hb using ht
  let t i := (i,!(b i))
  have hs (p) (hp : f p.1 ≠ f (R p).1) : p = t p.1 ∧ R p = t (R p).1 := by
    have ha : R (R (R p)) ≠ p := fun h => hp (hi p h)
    have hc (q) (hq : R (R (R q)) ≠ q) : q = t q.1 := by
      obtain ⟨i,j⟩ := q
      have h : j ≠ b i := fun h => hq (h.symm ▸ hb i)
      simp only [t,Prod.mk.injEq,true_and]
      revert h; cases b i <;> cases j <;> simp
    exact ⟨hc p ha, hc (R p) (fun h => ha (R.injective h))⟩
  let S := univ.filter fun i => f i = d
  let B := univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1
  have hlo : 6 ≤ B.card := by
    have pair (e : Bool) : 2 ≤ (univ.filter fun i => f i = e).card := by
      obtain ⟨u,v,h⟩ := hn
      obtain ⟨i,hf⟩ : ∃ i, f i = e := by
        by_cases h' : f u = e
        · exact ⟨u,h'⟩
        exact ⟨v,by revert h h'; cases f u <;> cases f v <;> cases e <;> simp⟩
      have hj : f (R (i,b i)).1 = e := (hi _ (hb i)).symm.trans hf
      have hsub : {i,(R (i,b i)).1} ⊆ univ.filter fun j => f j = e := by
        intro j hj'
        simp only [mem_insert,mem_singleton] at hj'
        rcases hj' with rfl|rfl <;> simp [hf,hj]
      have hcard := card_le_card hsub
      rwa [card_pair (hR (i,b i))] at hcard
    let U := univ.filter fun i => f i = true
    have hu : Uᶜ = univ.filter fun i => f i = false := by ext; simp [U]
    have heq (i) : decide (i ∈ U) = f i := by simp [U]
    have hh := h6 U (pair true) (by rw [hu]; exact pair false)
    simpa only [B,boundary,heq,card_filter,jump,ite_not] using hh
  by_contra! hd
  let A := S.image t ∪ S.image (R.symm ∘ t)
  have hsub : B ⊆ A := by
    intro p hp
    have h := (mem_filter.mp hp).2
    by_cases e : f p.1 = d
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩,(hs p h).1.symm⟩)
    have hx : f (R p).1 = d := by
      revert h e; cases f p.1 <;> cases f (R p).1 <;> cases d <;> simp
    refine mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hx⟩,?_⟩)
    simp only [Function.comp_apply,← (hs p h).2,R.symm_apply_apply]
  have hhi : A.card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  change S.card < 4 at hd
  have hbA := card_le_card hsub
  have eq := eq_of_subset_of_card_le hsub (by omega)
  have exposed (i) (h : f i = d) : Exposed R f i := by
    have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
    have hf : t i ∈ B := eq.symm ▸ mem_union_left _ (mem_image_of_mem t hm)
    have hg : R.symm (t i) ∈ B :=
      eq.symm ▸ mem_union_right _ (mem_image_of_mem (R.symm ∘ t) hm)
    exact ⟨_,(mem_filter.mp hf).2,Ne.symm (by simpa only [R.apply_symm_apply]
      using (mem_filter.mp hg).2)⟩
  obtain ⟨i,hi'⟩ : S.Nonempty := card_pos.mp (by omega)
  have hf := (mem_filter.mp hi').2
  exact he (i,b i) (hb i) (exposed i hf) (exposed _ ((hi _ (hb i)).symm.trans hf))


/-- This condition tests only cuts with four or more labels on each side.
Each label has a port on a triangle. -/
theorem charges_of_large_sides (hR : ∀ p, p.1 ≠ (R p).1)
    (h6 : SixCuts (fun p => (p.1,(R p).1)))
    (ht : ∀ i, ∃ b, R (R (R (i,b))) = (i,b))
    (a : I → ℕ) (ha : (∑ i, a i) ≤ 8)
    (hs : ∀ f : I → Bool,
      (∀ d, 4 ≤ (univ.filter fun i => f i = d).card) →
      (∀ p, R (R (R p)) = p → f p.1 = f (R p).1) →
      8 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card +
        ∑ i ∈ univ.filter (fun i => f i = true), a i) :
    TriangleCharges R :=
  ⟨a,ha,fun f hn hi he => hs f (large_side hR h6 ht hn hi he) hi⟩

#print axioms charges_of_large_sides
end
end RailBridge.Subdivision.LineCore
