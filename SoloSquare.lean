import PairShare
import PairLinks

/-!
# One tour for a matching of the compressed graph

If a square touches a triangle, its other end belongs to a pair.
A selected cross edge can then give the required row on the triangle.
The two unmatched rows connect that triangle without repairs.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B)

theorem priority_links [Fintype V] [Nonempty B]
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    let q := fun p => decide (priorityEdge a R j t p ∉ D)
    Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1))
      (squareEdges a t (pairRow a j t D q) q ∪
        squareEdges a t (fun _ => false) (fun _ => false)) := by
  intro q
  obtain ⟨b⟩ := ‹Nonempty B›
  refine pair_links a t (pairMark j D) _ _ _ ⟨_, Or.inl (hi (b,false))⟩ hall
    (priority_cross j D _ hj (priority_count a R j t D hj hsep hD)) ?_
  intro f hsel _ p hp
  by_cases h₂ : a (a p) = p
  · have hm : (j p).1 ∉ D := by simpa [h₂, pairMark_eq j D hj] using hp
    rcases pairRow_inside a j t D q hd p h₂ hm with h₀ | h₀
    · simpa [h₂, eq_comm] using hsel p (Or.inl h₀)
    · simpa [h₂] using hsel (a p) (Or.inl h₀)
  have hrow (z : B × Bool) (hz : z.1 ∉ D) : f (i (R z)) = f (i (R (R z))) := by
    simpa [ha] using hsel (i z) (Or.inl (priority_row a R j i t D hi hji ha hD z hz))
  obtain ⟨z, rfl⟩ := show ∃ z, i z = p from ⟨_, hij p h₂⟩
  rw [ha]
  by_cases hm : (R (R z)).1 ∈ D
  · have h := hD z
    rw [if_pos hm] at h
    have hn : z.1 ∉ D ∧ (R z).1 ∉ D := by split_ifs at h <;> simp_all
    have he := hrow (R z) hn.2
    rw [htri] at he
    exact he.symm.trans (hrow z hn.1).symm
  · simpa [htri] using hrow (R (R z)) hm

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem priority_tour [Fintype V]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ p, x ∈ L p)
    (hL : ∀ p, 2 ≤ (L p).length)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    ∃ l, IsTour r l ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      let u := priorityEdge a R j t
      let w := fun z => c (portCity r L z) (portCity r L (squareCaps a t z))
      let A := fun p => w (sidePort a t p false)
      let b := fun p => w (sidePort a t p true)
      pathCost c r l r ≤
        ∑ p, (line c (L p) + (if doubleEdge a j t u p ∈ D then line c (L p) else 0) +
          ((if (j p).1 ∈ D then 0 else A p) + if u p ∈ D then 0 else b p)) := by
  letI : Nonempty B := ⟨(j (hcover r).choose).1⟩
  let q := fun p => decide (priorityEdge a R j t p ∉ D)
  have hs := priority_count a R j t D hj hsep hD
  obtain ⟨l, hl, he⟩ := square_walk r L hcover hL a t (pairMark j D) (pairDouble a j t D q)
    (pairRow a j t D q) q (fun _ => false)
    (by simp [pairRow, pairMark_eq j D hj])
    (pairDouble_count a R j i t D q hj hd hi hji hij ha hD) (priority_cross j D _ hj hs)
    (priority_links a R j i t D hj hd hi hji hij ha hsep htri hD hall)
  refine ⟨l, hl, ?_⟩
  intro c hc h0 ht u w A b
  have hn (x y : X) : 0 ≤ c x y := by linarith only [h0 x, hc x y, ht x y x]
  apply le_trans (he c hc h0 ht)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [doubleEdge_spec a j t D _ hd hs]
  simp only [q, decide_eq_true_eq, ite_not, Bool.false_eq_true, if_false, mul_zero, add_zero]
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  by_cases hm : (j p).1 ∈ D
  · simp [pairRow, hm]
  · rw [if_neg hm]
    split
    · exact le_rfl
    · exact hn _ _

#print axioms priority_links
#print axioms priority_tour

end RailBridge
