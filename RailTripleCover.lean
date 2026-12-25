import RailTripleSwitch
import RationalSplitCover

/-!
# Pack the projected edges with a balanced choice of paths and cap edges

The number of matched switches at each path is at most the number of direct
cap edges available there. Cancel each change on a distinct row at this path.
The choices for different paths can use the same row.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts TourCertificate TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
    {R : Equiv.Perm (I × Bool)} {D : Fin (3*k) → Finset I} {S : Fin (3*k) → Finset (I × Bool)}

private theorem cost_sum (hd : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hs : ∀ p, (univ.filter fun j => p ∈ S j).card = k)
    (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) :
    (∑ j, initial R (D j) (S j) c) = k * ((∑ i, (2 * steps c i + skips c i)) +
      ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) := by
  simp only [initial,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin (3*k))))
      (t := (univ : Finset (I × Bool))),sum_comm
      (s := (univ : Finset (Fin (3*k)))) (t := (univ : Finset (I × Bool)))]
  have hu (i) : (univ.filter fun j => i ∉ D j).card = 2*k := by
    have := filter_card_add_filter_neg_card_eq_card (s := univ) (fun j => i ∈ D j)
    rw [hd,card_univ,Fintype.card_fin] at this
    omega
  simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,hd,hs,hu,Nat.cast_mul,
    Nat.cast_ofNat,sum_add_distrib,← mul_sum,mul_zero]
  ring

/-- A balanced selection yields exactly the required edge counts for all prices. -/
theorem selection_tours (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (h : ∀ j, Selection R (D j) (S j)) (hd : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hs : ∀ p, (univ.filter fun j => p ∈ S j).card = k) :
    ∃ l : Fin (3*k) → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ u v, c u v = c v u) →
        (∑ j, pathCost c r (l j) r) = k * ((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) := by
  choose F hF ht using fun j => (h j).tours hR r
  have havail (i) : (univ.filter fun j => i ∈ F j).card ≤
      (univ.filter fun j => (i,false) ∈ S j).card := by
    rw [hs]
    refine le_trans ?_ (hd i).le
    exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,hF j (mem_filter.mp hj).2⟩
  choose B hB hcard using fun i => exists_subset_card_eq (havail i)
  let P (j : Fin (3*k)) := univ.filter fun i => j ∈ B i
  have hp (j i) (hi : i ∈ P j) : (i,false) ∈ S j :=
    (mem_filter.mp (hB i (mem_filter.mp hi).2)).2
  choose l hl hc using fun j => ht j (P j) (hp j)
  refine ⟨l,hl,fun c hsym => ?_⟩
  simp_rw [fun j => hc j c hsym]
  rw [sum_add_distrib,cost_sum hd hs,sum_comm (s := (univ : Finset (Fin (3*k)))),
    add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  have he : (univ.filter fun j => i ∈ P j) = B i := by ext j; simp [P]
  rw [sum_sub_distrib,sum_ite,sum_ite,sum_const_zero,sum_const_zero,add_zero,add_zero,
    sum_const,sum_const,he,hcard,sub_self]

/-- Test the signed cost identity on one symmetric edge at a time. -/
theorem pack_of_tours {V : Type} [Fintype V] [DecidableEq V] {r : V}
    {U : V → V → V → ℝ} {m : V → V → V → ℕ}
    (hu : TripleWeights U) (hm : ∀ i j l, 3 * U i j l = m i j l)
    (l : Fin (3*k) → List V) (hl : ∀ j, IsTour r (l j))
    (ho : ∀ c, (∀ u v, c u v = c v u) →
      (∑ j, pathCost c r (l j) r) = k * (3 * objective c (used U))) :
    Packed r k (fun i j l => k * m i j l) := by
  refine ⟨l,hl,fun u v => ?_⟩
  apply Nat.cast_injective (R := ℝ)
  have hs (a b) : edgeInd u v a b = edgeInd u v b a := by
    rw [← edgeUse_cast_real,← edgeUse_cast_real,edgeUse_right_comm]
  simp only [Nat.cast_sum,Nat.cast_mul,pathEdgeCount_cast,← hm,← mul_sum]
  rw [ho _ hs,CutObjectives.objective_edge_value hu.symmetric]
  rfl

/-- A perfect matching of the cubic graph gives a connected selection.
Use the direct edge into each marked tip and the shortcut out of it. -/
theorem triangle_selection (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
    4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) {M : Finset I} (hm : Matching R M) :
    Selection R M (univ.filter fun p => (R p).1 ∈ M) := by
  constructor
  · intro p
    have hh := hm p
    unfold Hits at hh
    simp only [mem_filter,mem_univ,true_and]
    omega
  intro g hg
  apply triangle_choice_connected R h4 htri M hm g
  intro p hp
  have he : R.symm p = R (R p) := by apply R.injective; simp [htri]
  simp [triangleChoice,trianglePorts,htri,he] at hp
  have hh := hm p
  unfold Hits at hh
  apply hg
  simp only [mem_filter,mem_univ,true_and]
  by_contra! h
  simp [hp,h.1,h.2] at hh

end RailBridge.Subdivision.Triangles

namespace RailBridge.Subdivision

open Finset FractionalCuts Triangles

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)}

/-- A single integral tensor records all the small matching cover multiplicities.
Any cover works in the forward direction, without a size restriction. -/
theorem triangle_rail_packing (n : ℕ) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ (U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ)
      (m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      (∀ c, (∀ i j, c i j = c j i) →
        3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) ∧
      ∀ r, used U ∈ convexHull ℝ (TourHull.points r) ∧
        (∀ k, Cover R k → Packed r k (fun i j l => k * m i j l)) ∧
        ∀ k, k < n+2 → (Packed r k (fun i j l => k * m i j l) ↔ Cover R k) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let a : City I (n+2) := (i,0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) a R hR h4
  obtain ⟨U,m,hu,hm,hi,ho,hw⟩ := rail_triples hR hx hv
  refine ⟨U,m,hu,hm,hi,ho,fun r => ?_⟩
  have hp (k) (hk : Cover R k) : Packed r k (fun i j l => k * m i j l) := by
    obtain ⟨D,hD,hcount⟩ := hk
    obtain ⟨l,hl,hc⟩ := selection_tours hR r
      (fun j => triangle_selection h4 htri (hD j)) hcount
      (fun p => by simpa using hcount (R p).1)
    exact pack_of_tours hu hi l hl fun c hs => by rw [hc c hs,ho c hs]
  refine ⟨?_,hp,fun k hk => ⟨fun ht => cover_of_walk_budget (by omega) hk hR htri hx hv
    (hw r k ht),hp k⟩⟩
  obtain ⟨k,hk,hcov⟩ := exists_matching_cover R hR h4 htri
  refine (hp k hcov).in_hull (rail_card r (by omega)) hk fun i j l => ?_
  rw [Nat.cast_mul,← hi]
  ring

#print axioms triangle_rail_packing

end RailBridge.Subdivision
