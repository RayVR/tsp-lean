import BridgeLists
import PortBridge
import RailTriples

/-!
# The mean of two opposite integral projections

The two orientations use the same paths. Each directs all cap cycles in
the reverse order of the other. The metric estimate needs no bridge law.
A bridge law puts the mean in the tour hull.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts TSPRealTours TourCertificate

variable {I J : Type} [Fintype I] [DecidableEq I] {n k : ℕ} {R : Equiv.Perm (I × Bool)}
    {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}

/-- Both projections have weight one half. The direction of each cap changes. -/
noncomputable def oppositeMean (R : Equiv.Perm (I × Bool)) (n : ℕ)
    (v w : City I (n+2)) : ℝ :=
  (used (directedTriples (rise R) (fall R)) v w +
    used (directedTriples (rise R.symm) (fall R.symm)) v w) / 2

omit [DecidableEq I] in
theorem reverse_value (hv : Value r R x) : Value r R.symm x := by
  intro c hs
  rw [hv c hs]
  have he : portSum r (rails (n+2)) R.symm c = portSum r (rails (n+2)) R c := by
    unfold portSum
    conv_lhs => rw [← Equiv.sum_comp R]
    refine sum_congr rfl fun p _ => ?_
    rw [Equiv.symm_apply_apply,hs]
  rw [he]

private theorem one_cost (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ v w, c v w = c w v)
    (ht : ∀ v w z, c v z ≤ c v w + c w z) :
    objective c (used (directedTriples (rise R) (fall R))) ≤ 4 / 3 * objective c x := by
  obtain ⟨hd,he⟩ := exits_of_mutual hx (rise R) (fall R) (arm_cost hv) (mutual_neighbor R)
  rw [directed_triples_objective _ _ (rise_fall_distinct hR) hd he c hs]
  have hle : (∑ i, (c i (rise R i) + c i (fall R i) + c (rise R i) (fall R i))) ≤
      2 * ∑ i, (c i (rise R i) + c i (fall R i)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith [ht (rise R i) i (fall R i),hs (rise R i) i]
  rw [arm_cost hv c hs] at hle
  linarith

/-- The same mean works for every symmetric cost that satisfies the triangle inequality. -/
theorem opposite_cost (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ v w, c v w = c w v)
    (ht : ∀ v w z, c v z ≤ c v w + c w z) :
    objective c (oppositeMean R n) ≤ 4 / 3 * objective c x := by
  have hr (p) : p.1 ≠ (R.symm p).1 := by simpa using (hR (R.symm p)).symm
  have h₁ := one_cost hR hx hv c hs ht
  have h₂ := one_cost hr hx (reverse_value hv) c hs ht
  unfold objective at *
  simp only [oppositeMean,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  linarith

variable [Fintype J] {S T : J → Finset (I × Bool)} {u : J → I → ℕ} {t : I → ℕ}

/-- A bridge law yields exactly the average projection with 36k tours. -/
theorem BridgeSplit.in_hull (h : BridgeSplit R k S T u t) (hk : 0 < k)
    (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1) (hx : SubtourFeasible x) (hv : Value r R x)
    (a : City I (n+2)) :
    oppositeMean R n ∈ convexHull ℝ (TourHull.points a) := by
  have hr (p) : p.1 ≠ (R.symm p).1 := by simpa using (hR (R.symm p)).symm
  obtain ⟨_,h₁,_,_,ho₁,_⟩ := rail_triples hR hx hv
  obtain ⟨_,h₂,_,_,ho₂,_⟩ := rail_triples hr hx (reverse_value hv)
  obtain ⟨l,hl,hc⟩ := h.both_lists hn hR a
  refine mem_convexHull_of_scaled_tours (rail_card a (by omega)) a (36*k) (by omega)
    (fun _ => 1) l hl ?_ ?_
  · simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      h.size,smul_eq_mul]
    omega
  intro v w
  have hsym := edgeInd_symm v w
  simp only [Nat.cast_one,one_mul,tourEdge,hc _ hsym,← ho₁ _ hsym,← ho₂ _ hsym,
    CutObjectives.objective_edge_value h₁.symmetric,CutObjectives.objective_edge_value h₂.symmetric,
    oppositeMean,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- A law of single edges that meets both ports only needs the ordinary edge budget. -/
theorem opposite_of_ports (hJ : Fintype.card J = 3*k) (hk : 0 < k)
    (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1) (hx : SubtourFeasible x) (hv : Value r R x)
    (hs : ∀ j, LineCore.CapComplement R (S j))
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (S j ∪ T j))
    (hb : ∀ p, copies S p + 2 * copies T p ≤ 2*k) (a : City I (n+2)) :
    oppositeMean R n ∈ convexHull ℝ (TourHull.points a) := by
  obtain ⟨_,_,_,h⟩ := bridge_split_of_ports hJ S T hs hc hb
  exact h.in_hull hk hn hR hx hv a

#print axioms opposite_cost
#print axioms BridgeSplit.in_hull
#print axioms opposite_of_ports

end RailBridge.Subdivision.Triangles
