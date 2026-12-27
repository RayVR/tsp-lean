import LinkPaths.GroupTours
import LinkPaths.ShoreTriples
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
  obtain ⟨hG,D,c,ho,hi,hD⟩ := H
  choose z hz hf hy using fun i =>
    shore_triples (hw i) (hr i) (hc i false) (hc i true) (hd i)
  obtain ⟨q,hq,he,h⟩ := ho.replace ha hy hl hr
  refine ⟨q,hq,he,added_disjoint hG hd,_,_,h,?_,?_⟩
  · rintro (j|⟨i,b⟩) e hu f hv hg <;>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu <;> obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    · exact congrArg Sum.inr (hi _ hx hy hg)
    have hh : Set.InjOn (z i) (L i b) := by cases b; exact hz i; exact hf i
    rw [hh hx hy hg]
  rintro (j|⟨i,b⟩) e hu <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  · simp [patch,hD j hx]
  cases b <;> simp [patch,hx]

#print axioms GroupOrders.expand

end
end RailBridge.SixBlock
