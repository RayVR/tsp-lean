import PathAverage
import TourHull
import SignedConvex

namespace BinaryFace
open Finset FractionalCuts LiftedSubtour TourHull TourMoments TreeBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Project level `d` to the edge variables. Require weight two on the specified cuts. -/
def projection (d : ℕ) (F : Finset (Finset V)) : Set (V → V → ℝ) :=
  {x | Tight F x ∧ ∃ m, Signed d m ∧ x = fun u v => m {(u,v)}}

theorem convex_projection (d : ℕ) (F : Finset (Finset V)) :
    Convex ℝ (projection d F) := by
  rintro x ⟨hx,m,hm,rfl⟩ y ⟨hy,n,hn,rfl⟩ a b ha hb hab
  exact ⟨hx.combine hy hab,_,hm.combine hn ha hb hab,rfl⟩

/-- A convex combination of compatible tours has a signed lift at each level. -/
theorem hull_subset (r : V) (d : ℕ) (F : Finset (Finset V)) :
    convexHull ℝ {x ∈ points r | Tight F x} ⊆ projection d F := by
  refine convexHull_min ?_ (convex_projection _ _)
  rintro x ⟨⟨hx,h01,_⟩,ht⟩
  have hb : ∀ u v, x u v ≤ 1 := by
    intro u v
    rcases h01 u v with he|he <;> simp [he]
  refine ⟨ht,moment x,signed (feasible_of_box hx hb) h01 d,?_⟩
  funext u v
  simpa only [moment_empty,insert_empty_eq,one_mul] using (moment_insert_one h01 ∅ u v).symm

/-- On the tight face of a full binary tree, level two and all higher levels
give the convex hull of the compatible tours. -/
theorem exact_projection (hn : 3 ≤ Fintype.card V) (r : V)
    (T : BinTree V) (ht : T.DisjointSubtrees) (hu : T.leaves = univ)
    {d : ℕ} (hd : 2 ≤ d) :
    projection d T.sides = convexHull ℝ {x ∈ points r | Tight T.sides x} := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine Set.Subset.antisymm ?_ (hull_subset r d _)
  rintro x ⟨hf,m,hm,rfl⟩
  refine restrict_cuts r (mem_convexHull hn r hm.base.symm ?_) hf
  intro c hc
  exact PathAverage.exists_tour_le (hm.mono hd) hc T ht hu hf r

/-- Each level-two projection on the face extends to all higher levels
with the same edge values and the same cut weights. -/
theorem extends_all (hn : 3 ≤ Fintype.card V) (r : V)
    (T : BinTree V) (ht : T.DisjointSubtrees) (hu : T.leaves = univ)
    {m : Finset (V × V) → ℝ} (hm : Signed 2 m)
    (hf : Tight T.sides (fun u v => m {(u,v)})) (d : ℕ) :
    ∃ n, Signed d n ∧ ∀ u v, n {(u,v)} = m {(u,v)} := by
  have hx : (fun u v => m {(u,v)}) ∈ projection 2 T.sides := ⟨hf,m,hm,rfl⟩
  rw [exact_projection hn r T ht hu le_rfl] at hx
  obtain ⟨_,n,hn',he⟩ := hull_subset r d _ hx
  exact ⟨n,hn',fun u v => congrFun (congrFun he.symm u) v⟩

#print axioms hull_subset
#print axioms exact_projection
#print axioms extends_all
end BinaryFace
