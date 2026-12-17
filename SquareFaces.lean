import BinaryFace
import SquareProjection
import PrismCombPrice

namespace SubtourSquares
open Finset FractionalCuts LiftedSubtour TourHull TourMoments TreeBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Order `d+1` for moments and order `d` for subtour matrices imply the signed tests at level `d`. -/
theorem SubtourSOS.signed {d : ℕ} {m : Finset (V × V) → ℝ} (h : SubtourSOS d m) :
    Signed d m := ⟨h.norm,feasible_eval h⟩

/-- Edge variables in the sum-of-squares relaxation with tight cuts. -/
def projection (d : ℕ) (F : Finset (Finset V)) : Set (V → V → ℝ) :=
  {x | Tight F x ∧ ∃ m, SubtourSOS d m ∧ x = fun u v => m {(u,v)}}

theorem projection_convex (d : ℕ) (F : Finset (Finset V)) :
    Convex ℝ (projection d F) := by
  rintro x ⟨hx,m,hm,rfl⟩ y ⟨hy,n,hn,rfl⟩ a b ha hb hab
  exact ⟨hx.combine hy hab,_,SquareProjection.subtourSOS_convex ha hb hab hm hn,rfl⟩

theorem hull_subset (r : V) (d : ℕ) (F : Finset (Finset V)) :
    convexHull ℝ {x ∈ points r | Tight F x} ⊆ projection d F := by
  refine convexHull_min ?_ (projection_convex _ _)
  rintro x ⟨⟨hx,h01,_⟩,ht⟩
  have hb : ∀ u v, x u v ≤ 1 := by
    intro u v
    rcases h01 u v with he|he <;> simp [he]
  refine ⟨ht,pointMoments x,pointMoments_subtourSOS x (feasible_of_box hx hb) h01 d,?_⟩
  funext u v
  simp [pointMoments]

theorem projection_subset (d : ℕ) (F : Finset (Finset V)) :
    projection d F ⊆ BinaryFace.projection d F := by
  rintro _ ⟨ht,m,hm,rfl⟩
  exact ⟨ht,m,hm.signed,rfl⟩

/-- On a tight binary tree, the order-three relaxation gives the tour hull.
All higher orders give the same projection. -/
theorem binary_face (hn : 3 ≤ Fintype.card V) (r : V)
    (T : BinTree V) (ht : T.DisjointSubtrees) (hu : T.leaves = univ)
    {d : ℕ} (hd : 2 ≤ d) :
    projection d T.sides = convexHull ℝ {x ∈ points r | Tight T.sides x} := by
  refine Set.Subset.antisymm ?_ (hull_subset r d _)
  rw [← BinaryFace.exact_projection hn r T ht hu hd]
  exact projection_subset _ _

/-- Order two gives the tour optimum on the scaled prism family without cut equalities. -/
theorem prism_price {I : Type*} [DecidableEq I] [Fintype I] {t : BinTree I}
    (ht : t.DisjointSubtrees) (hc : t.leaves = univ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    {d : ℕ} (hd : 1 ≤ d) :
    let value := ε * PrismGap.baseline t + (10 + 2 * β) * (Fintype.card I : ℝ)
    let price := fun m : Finset (PrismPoint.V I × PrismPoint.V I) → ℝ =>
      objective (PrismScale.cost t ε β) (fun u v => m {(u,v)})
    (∀ m, SubtourSOS d m → value ≤ price m) ∧
      ∃ m, SubtourSOS d m ∧ price m = value := by
  intro value price
  constructor
  · intro m hm
    exact (PrismCombPrice.signed_one_exact ht hc hε hβ).1 m (hm.signed.mono hd)
  obtain ⟨_,⟨r,l,htour,hvalue,_⟩⟩ := PrismScale.exact_optima ht hc hε hβ
  have hn : 3 ≤ Fintype.card (PrismPoint.V I) := by
    have hi := Fintype.card_pos_iff.mpr (show Nonempty I from
      t.leaves_nonempty.to_subtype.map Subtype.val)
    simp only [PrismPoint.V,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨x,hx,ho⟩ := mem_of_tour hn htour
  have hb : ∀ u v, x u v ≤ 1 := by
    intro u v
    rcases hx.2.1 u v with he|he <;> simp [he]
  refine ⟨pointMoments x,pointMoments_subtourSOS x (feasible_of_box hx.1 hb) hx.2.1 d,?_⟩
  simp only [price,pointMoments,prod_singleton]
  exact (ho _ (PrismScale.symm t ε β)).trans hvalue

#print axioms SubtourSOS.signed
#print axioms binary_face
#print axioms prism_price
end SubtourSquares
