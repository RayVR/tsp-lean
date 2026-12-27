import LinkPaths.Expose
import LinkPaths.Replace

/-!
# New triples at successive six-edge cuts

The joining edges keep all earlier groups. Each new piece can
have two more triples. All the vertices still have degree six.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E J : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool} {G : J → Finset E}
    {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {L : ∀ i, Bool → Finset (F i)}

/-- Retain all groups on the old links. Add the two groups of each
replacement as groups on the new links. -/
def added (G : J → Finset E) (L : ∀ i, Bool → Finset (F i)) :
    J ⊕ (B × Bool) → Finset (Sigma F ⊕ E)
  | .inl j => (G j).image Sum.inr
  | .inr (i,b) => (L i b).image fun e => .inl ⟨i,e⟩

omit [Fintype B] [Fintype E] [∀ i, Fintype (F i)] in
private theorem added_disjoint (hG : ∀ i j, ∀ e ∈ G i, e ∈ G j → i = j)
    (hd : ∀ i, Disjoint (L i false) (L i true)) :
    ∀ i j, ∀ e ∈ added G L i, e ∈ added G L j → i = j := by
  rintro (i|⟨i,b⟩) (j|⟨j,c⟩) e he hf <;>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he <;> obtain ⟨y,hy,h⟩ := mem_image.mp hf
  · obtain rfl := Sum.inr.inj h
    rw [hG _ _ _ hx hy]
  · contradiction
  · contradiction
  have hi : j = i := congrArg Sigma.fst (Sum.inl.inj h)
  subst j
  obtain rfl : y = x := by simpa using h
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp (hd i) hx hy).elim
  · exact (disjoint_left.mp (hd i) hy hx).elim
  rfl

/-- Choose the labels of the second group at each vertex after the
replacement. Every earlier prescription is still available. -/
theorem Flexible.expand {P : Finset E} (H : Flexible (baseSix a) G P)
    (ha : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 6)
    (hw : ∀ i, ∀ S : Finset (U i), S.Nonempty → S ≠ univ →
      6 ≤ (border (d i) S).card + (univ.filter fun w => t i w ∈ S).card)
    (hc : ∀ i b, (L i b).card ≤ 3)
    (hd : ∀ i, Disjoint (L i false) (L i true)) :
    ∃ q : Sigma U × Hub ≃ (Sigma F ⊕ E) × Bool, baseSix q = varied a d t ∧
      (∀ v, Function.Injective (fun w => (q (v,w)).1)) ∧
      Flexible (baseSix q) (added G L) (patch P (fun i => L i true)) := by
  obtain ⟨hG,hs,ho⟩ := H
  obtain ⟨q,hq,he⟩ := number_ports (varied_loopless ha hl t) (varied_regular a hr)
  refine ⟨q,hq,he,added_disjoint hG hd,?_,fun x hx => ?_⟩
  · rintro (j|⟨i,b⟩)
    · exact card_image_le.trans (hs j)
    exact card_image_le.trans (hc i b)
  have hx' (j) : Set.InjOn (x ∘ Sum.inr) ↑(G j ∩ P) := by
    have hi (e) (hu : e ∈ G j ∩ P) : Sum.inr e ∈ added G L (.inl j) ∩
        patch P (fun i => L i true) := by simpa [added,patch] using hu
    exact fun e hu f hv hw => Sum.inr.inj (hx _ (hi e hu) (hi f hv) hw)
  obtain ⟨D,c,h,hi,hD,hp⟩ := ho _ hx'
  have hv (i) : Set.InjOn (fun e => x (.inl ⟨i,e⟩)) (L i true) := by
    have hj (e) (hu : e ∈ L i true) : Sum.inl ⟨i,e⟩ ∈ added G L (.inr (i,true)) ∩
        patch P (fun i => L i true) := by
      exact mem_inter.mpr ⟨mem_image_of_mem _ hu,by simp [patch,hu]⟩
    intro e hu f hv hw
    simpa using hx _ (hj e hu) (hj f hv) hw
  choose z hz hf hy hw' using fun i =>
    shore_expose (hw i) (hr i) (hc i false) (hc i true) (hd i) (hv i)
  rw [hq]
  refine ⟨_,_,h.expand ha hy,?_,?_,?_⟩
  · rintro (j|⟨i,b⟩) e hu f hv hg <;>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu <;> obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    · exact congrArg Sum.inr (hi _ hx hy hg)
    have hh : Set.InjOn (z i) (L i b) := by cases b; exact hz i; exact hf i
    rw [hh hx hy hg]
  · rintro (j|⟨i,b⟩) e hu <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    · simp [patch,hD j hx]
    cases b <;> simp [patch,hx]
  rintro (⟨i,e⟩|e) hu <;> simp only [patch,mem_filter,mem_univ,true_and] at hu
  · exact ⟨by simp [patch,hu],hw' _ _ hu⟩
  exact ⟨by simp [patch,(hp e hu).1],(hp e hu).2⟩

#print axioms Flexible.expand

/-- At each stage add two arbitrary disjoint groups of up to three
links at each replacement. The same rule applies at the next stage. -/
theorem GroupOrders.expand (H : GroupOrders (baseSix a) G)
    (ha : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 6)
    (hw : ∀ i, ∀ S : Finset (U i), S.Nonempty → S ≠ univ →
      6 ≤ (border (d i) S).card + (univ.filter fun w => t i w ∈ S).card)
    (hc : ∀ i b, (L i b).card ≤ 3)
    (hd : ∀ i, Disjoint (L i false) (L i true)) :
    ∃ q : Sigma U × Hub ≃ (Sigma F ⊕ E) × Bool, baseSix q = varied a d t ∧
      (∀ v, Function.Injective (fun w => (q (v,w)).1)) ∧
      GroupOrders (baseSix q) (added G L) := by
  obtain ⟨q,hq,he,h⟩ := (H.expose (.inl rfl)).expand ha hl hr hw hc hd
  exact ⟨q,hq,he,h.close⟩

#print axioms GroupOrders.expand

end
end RailBridge.SixBlock
