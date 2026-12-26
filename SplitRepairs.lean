import SubspaceRepairs
import BoundaryTolls

/-!
# Capacity tests for split conflicts

A price bound on each action is unnecessary. One law must pay
for the conflicts under all the resource limits.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {R : I → J → Prop} {A : I → E → Prop} {B : J → E → Prop}
    {p : I → ℝ} {q : J → ℝ} {cap : E → ℝ}

open Classical

variable [DecidableEq E] {K : Type} {L : I → K → Prop} {H : J → K → Prop}

/-- The extra test on the left includes all split actions. -/
def splitTest (L : I → K → Prop) (k : Option K) (i : I) : Prop :=
  k.elim (∃ k', L i k') (L i)

/-- Its opposite test includes right actions that reject all splits. -/
def banTest (H : J → K → Prop) (k : Option K) (j : J) : Prop :=
  k.elim (∀ k', H j k') (H j)

/-- Each blocked rectangle lies in one split conflict or in the total split conflict. -/
theorem route_iff_splits (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (hL : ∀ i k k', L i k → L i k' → k = k')
    (hH : ∀ j k k', H j k → H j k' → k ≠ k' → ∀ k'', H j k'')
    (hR : ∀ i j, R i j ↔ Join.Compatible L H i j) :
    Routed p q R (fun i j e => A i e ∧ B j e) cap ↔
    ∀ k (D F : Finset E), (∑ i ∈ confined (splitTest L k) A D, p i) +
      (∑ j ∈ confined (banTest H k) B F, q j) ≤ (∑ j, q j) + ∑ e ∈ D ∩ F, cap e := by
  apply route_iff_blocks hp hq he hc (L := splitTest L) (H := banTest H)
  · intro k i j hi hj h
    cases k with
    | none =>
      change ∃ k, L i k at hi
      obtain ⟨k,hk⟩ := hi
      exact (hR i j).mp h k hk ((show ∀ k, H j k from hj) k)
    | some k => exact (hR i j).mp h k hi hj
  intro S T hS hT h
  obtain ⟨i,hi⟩ := hS
  obtain ⟨j,hj⟩ := hT
  have clash (x) (hx : x ∈ S) (y) (hy : y ∈ T) : ∃ k, L x k ∧ H y k := by
    have hb := mt (hR x y).mpr (h x hx y hy)
    unfold Join.Compatible at hb
    push_neg at hb
    exact hb
  have ban (x) (hx : x ∈ S) (k) (hk : L x k) (y) (hy : y ∈ T) : H y k := by
    obtain ⟨l,hL',hH'⟩ := clash x hx y hy
    rwa [hL x k l hk hL']
  obtain ⟨k,hk,_⟩ := clash i hi j hj
  by_cases hall : ∀ x ∈ S, L x k
  · exact ⟨some k,hall,ban i hi k hk⟩
  push_neg at hall
  obtain ⟨x,hx,hn⟩ := hall
  obtain ⟨l,hl,_⟩ := clash x hx j hj
  refine ⟨none,fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨t,ht,_⟩ := clash a ha j hj
    exact (show ∃ s, L a s from ⟨t,ht⟩)
  exact hH b k l (ban i hi k hk b hb) (ban x hx l hl b hb) (fun he => hn (he.symm ▸ hl))

#print axioms route_iff_splits

end
end RailBridge.Interface
