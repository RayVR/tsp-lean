import PortStars.Tours
import CycleMixtures.Budget
import FreeSpan

/-!
# Remove loops after contraction

An internal edge becomes a loop in the quotient. Its color has no
effect on either component count. Omit these loops for the next expansion.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank CycleMixture
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

/-- The quotient on the links only. -/
def linkGraph (g : E → V × V) (l : V → I) (e : ↥(changes g l)) : I × I :=
  (l (g e.val).1,l (g e.val).2)

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem link_sum {M : Type} [AddCommMonoid M] (g : E → V × V) (l : V → I)
    (P : Finset E) (b : E → M) :
    (∑ e ∈ P.subtype (· ∈ changes g l), b e.val) = ∑ e ∈ P ∩ changes g l, b e := by
  refine sum_bij (fun e _ => e.val) (fun e he => mem_inter.mpr ⟨mem_subtype.mp he,e.property⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  exact fun e he => ⟨⟨e,(mem_inter.mp he).2⟩,mem_subtype.mpr (mem_inter.mp he).1,rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] in
theorem link_cut (g : E → V × V) (l : V → I) (A : Finset I) :
    (border (linkGraph g l) A).card = (border (Prod.map l l ∘ g) A).card := by
  refine card_bij (fun e _ => e.val) (fun e he => by
    have h := mem_border.mp he
    exact mem_border.mpr h)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro e he
  have hn : l (g e).1 ≠ l (g e).2 := fun hh =>
    mem_border.mp he (by simp [hh])
  have h := mem_border.mp he
  exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,hn⟩⟩,mem_border.mpr h,rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem link_even {X : Finset ↥(changes g l)} (hx : EvenState (linkGraph g l) X) :
    EvenState (Prod.map l l ∘ g) (X.image Subtype.val) := by
  intro f
  rw [sum_image (Subtype.val_injective.injOn)]
  exact hx f

omit [Fintype V] [DecidableEq V] in
private theorem link_parts (g : E → V × V) (l : V → I) (A : Finset E) :
    clusters (Prod.map l l ∘ g) A univ =
      clusters (linkGraph g l) (A.subtype (· ∈ changes g l)) univ := by
  have h : paths (Prod.map l l ∘ g) A univ =
      paths (linkGraph g l) (A.subtype (· ∈ changes g l)) univ := by
    refine Setoid.ext fun i j => ?_
    constructor
    · intro ha f hf
      refine ha f (fun e he => ?_)
      change f (l (g e).1) = f (l (g e).2)
      by_cases hh : l (g e).1 = l (g e).2
      · rw [hh]
      exact hf ⟨e,mem_filter.mpr ⟨mem_univ _,hh⟩⟩ (mem_inter.mpr
        ⟨mem_subtype.mpr (mem_inter.mp he).1,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)
    intro ha f hf
    refine ha f (fun e he => ?_)
    exact hf e.val (mem_inter.mpr ⟨mem_subtype.mp (mem_inter.mp he).1,
      mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)
  unfold clusters
  rw [h]

omit [Fintype V] [DecidableEq V] in
theorem link_excess (g : E → V × V) (l : V → I) (D X : Finset E) :
    pairExcess (Prod.map l l ∘ g) D X =
      pairExcess (linkGraph g l) (D.subtype (· ∈ changes g l)) (X.subtype (· ∈ changes g l)) := by
  have ha : (X ∪ D).subtype (· ∈ changes g l) =
      X.subtype (· ∈ changes g l) ∪ D.subtype (· ∈ changes g l) := by ext; simp
  have hb : ((univ \ X) ∪ D).subtype (· ∈ changes g l) =
      (univ \ X.subtype (· ∈ changes g l)) ∪ D.subtype (· ∈ changes g l) := by ext; simp
  rw [pairExcess,link_parts,link_parts,ha,hb,pairExcess]

#print axioms link_excess

end
end RailBridge.SixBlock
