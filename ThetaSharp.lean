import ThetaTour
import RankObstruction
import StretchRails
import TourPermutation

/-!
# Sharp three-rail bound

The proof multiplies each edge cost by two and removes one unit at each hub endpoint.
-/

namespace ThetaSharp

open TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices at one of the two hubs. -/
def hubs (h : ℕ) (pos : V → ℕ) : Finset V :=
  Finset.univ.filter fun u => pos u = 0 ∨ pos u = h

/-- The unit endpoint value for a hub. -/
private def hubNat (h a : ℕ) : ℕ :=
  if a = 0 ∨ a = h then 1 else 0

def hubPotential (h : ℕ) (pos : V → ℕ) (u : V) : ℝ :=
  hubNat h (pos u)

/-- Multiply each internal position by two and subtract one unit. -/
private def stretchNat (h a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = h then 2 * h - 2 else 2 * a - 1

def stretchedPos (h : ℕ) (pos : V → ℕ) (u : V) : ℕ :=
  stretchNat h (pos u)

omit [Fintype V] [DecidableEq V] in
private theorem stretchedPos_le (h : ℕ) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (hh : 3 ≤ h) (u : V) :
    stretchedPos h pos u ≤ 2 * h - 2 := by
  have hu := hpos u
  unfold stretchedPos stretchNat
  split_ifs <;> omega

omit [Fintype V] [DecidableEq V] in
private theorem stretched_zero (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (i : Fin 3) :
    ∃ u, lane u = i ∧ stretchedPos h pos u = 0 := by
  obtain ⟨u, hu, hp⟩ := hcover i 0 (by omega)
  exact ⟨u, hu, by simp [stretchedPos, stretchNat, hp]⟩

omit [Fintype V] [DecidableEq V] in
private theorem stretched_between (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (hh : 3 ≤ h) (i : Fin 3) {x y : Fin (2 * h - 2)}
    (hxy : x.val + 2 ≤ y.val) :
    ∃ u, lane u = i ∧ x.val < stretchedPos h pos u ∧ stretchedPos h pos u ≤ y.val := by
  rcases Nat.even_or_odd x.val with hx | hx
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨u, hlu, hpu⟩ := hcover i (k + 1) (by
      have hy := y.isLt
      omega)
    have hj : k + 1 < h := by
      have hy := y.isLt
      omega
    refine ⟨u, hlu, ?_, ?_⟩
    · simp [stretchedPos, stretchNat, hpu, ne_of_lt hj]
      omega
    · simp [stretchedPos, stretchNat, hpu, ne_of_lt hj]
      omega
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨u, hlu, hpu⟩ := hcover i (k + 2) (by
      have hy := y.isLt
      omega)
    have hj : k + 2 < h := by
      have hy := y.isLt
      omega
    refine ⟨u, hlu, ?_, ?_⟩
    · simp [stretchedPos, stretchNat, hpu, ne_of_lt hj]
      omega
    · simp [stretchedPos, stretchNat, hpu, ne_of_lt hj]
      omega

private theorem same_bound_nat (h a b : ℕ) (ha : a ≤ h) (hb : b ≤ h) (hh : 3 ≤ h) :
    Nat.dist (stretchNat h a) (stretchNat h b) + hubNat h a + hubNat h b ≤
      2 * max 1 (Nat.dist a b) := by
  unfold stretchNat hubNat Nat.dist
  split_ifs <;> omega

private theorem left_bound_nat (h a b : ℕ) :
    stretchNat h a + stretchNat h b + hubNat h a + hubNat h b ≤
      2 * max 1 (a + b) := by
  unfold stretchNat hubNat
  split_ifs <;> omega

private theorem right_bound_nat (h a b : ℕ) (ha : a ≤ h) (hb : b ≤ h) (hh : 3 ≤ h) :
    2 * (2 * h - 2) - (stretchNat h a + stretchNat h b) + hubNat h a + hubNat h b ≤
      2 * max 1 (2 * h - (a + b)) := by
  unfold stretchNat hubNat
  split_ifs <;> omega

private theorem same_bound (h a b : ℕ) (ha : a ≤ h) (hb : b ≤ h) (hh : 3 ≤ h) :
    (Nat.dist (stretchNat h a) (stretchNat h b) : ℝ) + hubNat h a + hubNat h b ≤
      2 * max 1 (Nat.dist a b : ℝ) := by
  exact_mod_cast same_bound_nat h a b ha hb hh

private theorem left_bound (h a b : ℕ) :
    (stretchNat h a : ℝ) + stretchNat h b + hubNat h a + hubNat h b ≤
      2 * max 1 ((a : ℝ) + b) := by
  exact_mod_cast left_bound_nat h a b

private theorem right_bound (h a b : ℕ) (ha : a ≤ h) (hb : b ≤ h) (hh : 3 ≤ h) :
    2 * ((2 * h - 2 : ℕ) : ℝ) - stretchNat h a - stretchNat h b +
        hubNat h a + hubNat h b ≤
      2 * max 1 (2 * (h : ℝ) - a - b) := by
  have hsA := stretchedPos_le h (fun _ : Unit => a) (fun _ => ha) hh ()
  have hsB := stretchedPos_le h (fun _ : Unit => b) (fun _ => hb) hh ()
  have hsumS : stretchNat h a + stretchNat h b ≤ 2 * (2 * h - 2) := by
    dsimp [stretchedPos] at hsA hsB
    omega
  have hsum : a + b ≤ 2 * h := by omega
  have hn := right_bound_nat h a b ha hb hh
  have hnR : ((2 * (2 * h - 2) - (stretchNat h a + stretchNat h b) +
      hubNat h a + hubNat h b : ℕ) : ℝ) ≤
      (2 * max 1 (2 * h - (a + b)) : ℕ) := by
    exact_mod_cast hn
  push_cast [Nat.cast_sub hsumS, Nat.cast_sub hsum] at hnR
  convert hnR using 1 <;> ring_nf

omit [Fintype V] [DecidableEq V] in
private theorem edge_bound (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (hh : 3 ≤ h) {u v : V} :
    ThetaMetric.dist (2 * h - 2) lane (stretchedPos h pos) u v +
        hubPotential h pos u + hubPotential h pos v ≤
      2 * max 1 (ThetaMetric.dist h lane pos u v) := by
  have hu := hpos u
  have hv := hpos v
  by_cases hlane : lane u = lane v
  · rw [ThetaMetric.dist_same _ _ _ hlane, ThetaMetric.dist_same _ _ _ hlane]
    exact same_bound h (pos u) (pos v) hu hv hh
  · rw [ThetaMetric.dist_cross _ _ _ hlane, ThetaMetric.dist_cross _ _ _ hlane]
    by_cases hleft : (pos u : ℝ) + pos v ≤ 2 * (h : ℝ) - pos u - pos v
    · rw [min_eq_left hleft]
      calc
        min ((stretchedPos h pos u : ℝ) + stretchedPos h pos v)
              (2 * ((2 * h - 2 : ℕ) : ℝ) - stretchedPos h pos u - stretchedPos h pos v) +
              hubPotential h pos u + hubPotential h pos v ≤
            (stretchedPos h pos u : ℝ) + stretchedPos h pos v +
              hubPotential h pos u + hubPotential h pos v := by
                linarith [min_le_left
                  ((stretchedPos h pos u : ℝ) + stretchedPos h pos v)
                  (2 * ((2 * h - 2 : ℕ) : ℝ) - stretchedPos h pos u - stretchedPos h pos v)]
        _ ≤ 2 * max 1 ((pos u : ℝ) + pos v) := left_bound h (pos u) (pos v)
    · rw [min_eq_right (le_of_not_ge hleft)]
      calc
        min ((stretchedPos h pos u : ℝ) + stretchedPos h pos v)
              (2 * ((2 * h - 2 : ℕ) : ℝ) - stretchedPos h pos u - stretchedPos h pos v) +
              hubPotential h pos u + hubPotential h pos v ≤
            2 * ((2 * h - 2 : ℕ) : ℝ) - stretchedPos h pos u - stretchedPos h pos v +
              hubPotential h pos u + hubPotential h pos v := by
                linarith [min_le_right
                  ((stretchedPos h pos u : ℝ) + stretchedPos h pos v)
                  (2 * ((2 * h - 2 : ℕ) : ℝ) - stretchedPos h pos u - stretchedPos h pos v)]
        _ ≤ 2 * max 1 (2 * (h : ℝ) - pos u - pos v) :=
          right_bound h (pos u) (pos v) hu hv hh

omit [Fintype V] [DecidableEq V] in
private theorem pathCost_double (c : V → V → ℝ) (a : V) (l : List V) (z : V) :
    pathCost (fun u v => 2 * c u v) a l z = 2 * pathCost c a l z := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih => simp [pathCost, ih b]; ring

omit [Fintype V] [DecidableEq V] in
private theorem arcs_ne_aux (a z : V) (l : List V) (hnd : (a :: l).Nodup)
    (hz : z ∉ a :: l) {e : V × V} (he : e ∈ SelectedCutTours.arcs a l z) :
    e.1 ≠ e.2 := by
  induction l generalizing a with
  | nil =>
      simp only [SelectedCutTours.arcs_nil, List.mem_singleton] at he
      cases he
      exact Ne.symm (by simpa using hz)
  | cons b l ih =>
      rw [SelectedCutTours.arcs_cons, List.mem_cons] at he
      rcases he with he | he
      · cases he
        have hnot := (List.nodup_cons.mp hnd).1
        exact fun h => hnot (List.mem_cons.mpr (.inl h))
      · apply ih b (List.nodup_cons.mp hnd).2 _ he
        intro hm
        exact hz (List.mem_cons.mpr (.inr hm))

omit [Fintype V] [DecidableEq V] in
private theorem arcs_ne_of_isTour {r : V} {l : List V} (ht : IsTour r l)
    (hne : l ≠ []) {e : V × V} (he : e ∈ SelectedCutTours.arcs r l r) : e.1 ≠ e.2 := by
  cases l with
  | nil => contradiction
  | cons b l =>
      rw [SelectedCutTours.arcs_cons, List.mem_cons] at he
      rcases he with he | he
      · cases he
        exact fun h => ht.2.1 (List.mem_cons.mpr (.inl h))
      · exact arcs_ne_aux b r l ht.1 (by simpa using ht.2.1) he

omit [Fintype V] in
private theorem adjusted_lower (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (hcover : ∀ i : Fin 3, ∀ x, x ≤ h →
      ∃ u, lane u = i ∧ pos u = x) (hh : 3 ≤ h)
    (c : V → V → ℝ) (hc : ∀ u v, c u v = if u = v then 0 else
      max 1 (ThetaMetric.dist h lane pos u v))
    {r : V} {l : List V} (ht : IsTour r l) :
    pathCost (ThetaMetric.dist (2 * h - 2) lane (stretchedPos h pos)) r l r ≤
      pathCost (fun u v => 2 * c u v -
        (hubPotential h pos u + hubPotential h pos v)) r l r := by
  have hlne : l ≠ [] := by
    let i : Fin 3 := if lane r = 0 then 1 else 0
    have hir : i ≠ lane r := by
      dsimp [i]
      generalize hr : lane r = j
      fin_cases j <;> simp [hr]
    obtain ⟨u, hlu, _⟩ := hcover i 0 (by omega)
    intro hl
    subst l
    have hur : u = r := (ht.2.2 u).resolve_right (by simp)
    subst u
    exact hir hlu.symm
  rw [← TourDecomposition.sum_arcs_eq_pathCost _ _ _ ht,
    ← TourDecomposition.sum_arcs_eq_pathCost _ _ _ ht]
  apply Finset.sum_le_sum
  intro e he
  rw [hc]
  rw [if_neg (arcs_ne_of_isTour ht hlne (List.mem_toFinset.mp he))]
  have hb := edge_bound h lane pos hpos hh (u := e.1) (v := e.2)
  linarith

/-- The graph charge has the sharp lower bound with all hub copies. -/
theorem tour_lower (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (hh : 3 ≤ h) (c : V → V → ℝ)
    (hc : ∀ u v, c u v = if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v))
    {r : V} {l : List V} (ht : IsTour r l) :
    (4 * h - 6 : ℕ) + (hubs h pos).card ≤ pathCost c r l r := by
  have hsparse := ThetaTour.tour_lower_sparse (2 * h - 2) lane (stretchedPos h pos)
    (stretchedPos_le h pos hpos hh)
    (fun i => stretched_zero h lane pos hcover i)
    (fun i _ _ hxy => stretched_between h lane pos hcover hh i hxy)
    (by omega) ht
  have hadj := adjusted_lower h lane pos hpos hcover hh c hc ht
  have hp := RankObstruction.pathCost_add_potential
    (fun u v => 2 * c u v - (hubPotential h pos u + hubPotential h pos v))
    (hubPotential h pos) ht
  have hpsum : (∑ u : V, hubPotential h pos u) = (hubs h pos).card := by
    have hn : (∑ u : V, hubNat h (pos u)) = (hubs h pos).card := by
      simp [hubNat, hubs]
    simp only [hubPotential]
    exact_mod_cast hn
  have hdouble := pathCost_double c r l r
  have hfun : (fun u v => hubPotential h pos u + hubPotential h pos v +
      (2 * c u v - (hubPotential h pos u + hubPotential h pos v))) =
      fun u v => 2 * c u v := by
    funext u v
    ring
  rw [hfun, hdouble] at hp
  rw [hpsum] at hp
  have hbound : (8 * h - 12 : ℕ) ≤
      pathCost (fun u v => 2 * c u v -
        (hubPotential h pos u + hubPotential h pos v)) r l r := by
    have hH : 4 * (2 * h - 2) - 4 = 8 * h - 12 := by omega
    rw [hH] at hsparse
    exact le_trans hsparse hadj
  have harith : 2 * ((4 * h - 6) + (hubs h pos).card) =
      (8 * h - 12) + 2 * (hubs h pos).card := by omega
  have harithR : (2 : ℝ) * (((4 * h - 6) + (hubs h pos).card : ℕ) : ℝ) =
      ((8 * h - 12 : ℕ) : ℝ) + 2 * ((hubs h pos).card : ℝ) := by
    exact_mod_cast harith
  push_cast at harithR
  nlinarith

/-- The public graph charge satisfies the sharp bound. -/
theorem graphDist_tour_lower (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (hh : 3 ≤ h) {r : V} {l : List V} (ht : IsTour r l) :
    (4 * h - 6 : ℕ) + (hubs h pos).card ≤
      pathCost (StretchRails.graphDist h lane pos) r l r := by
  apply tour_lower h lane pos hpos hcover hh _ _ ht
  intro u v
  rfl

/-- The bound has the vertex-count form when each internal rail position is unique. -/
theorem graphDist_tour_lower_of_card (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (hh : 3 ≤ h)
    (hcard : Fintype.card V = (hubs h pos).card + 3 * (h - 1))
    {r : V} {l : List V} (ht : IsTour r l) :
    (Fintype.card V + h - 3 : ℕ) ≤
      pathCost (StretchRails.graphDist h lane pos) r l r := by
  have hbound := graphDist_tour_lower h lane pos hpos hcover hh ht
  have heq : Fintype.card V + h - 3 = 4 * h - 6 + (hubs h pos).card := by
    omega
  rw [heq]
  simpa only [Nat.cast_add] using hbound

#print axioms tour_lower
#print axioms graphDist_tour_lower
#print axioms graphDist_tour_lower_of_card

end ThetaSharp
