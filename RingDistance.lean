import ThetaMetric
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
The cycle with two times the rail height has two antipodal endpoints.
Its graph distance is the shorter circular distance.
-/

namespace RingGap

/-- The cycle graph has `2 * h` vertices. -/
abbrev graph (h : ℕ) := SimpleGraph.cycleGraph (2 * h)

/-- The first semicircle has rail zero. The second semicircle has rail one. -/
def lane (h : ℕ) (u : Fin (2 * h)) : Fin 3 :=
  if u.val ≤ h then 0 else 1

/-- The position is the distance from the nearest endpoint on its semicircle. -/
def pos (h : ℕ) (u : Fin (2 * h)) : ℕ :=
  if u.val ≤ h then u.val else 2 * h - u.val

/-- The first endpoint has index zero. -/
def start (h : ℕ) (hz : 3 ≤ h) : Fin (2 * h) := ⟨0, by omega⟩

/-- The second endpoint has index `h`. -/
def finish (h : ℕ) (hz : 3 ≤ h) : Fin (2 * h) := ⟨h, by omega⟩

private def ringDist (h : ℕ) (u v : Fin (2 * h)) : ℕ :=
  min (Nat.dist u.val v.val) (2 * h - Nat.dist u.val v.val)

/-- The cycle is connected. -/
theorem connected (h : ℕ) (hz : 3 ≤ h) : (graph h).Connected := by
  let u : Fin (2 * h) := ⟨0, by omega⟩
  letI : Nonempty (Fin (2 * h)) := ⟨u⟩
  exact ⟨SimpleGraph.cycleGraph_preconnected⟩

/-- Each cycle vertex has degree two. -/
theorem degree_two (h : ℕ) (hz : 3 ≤ h) (u : Fin (2 * h)) :
    (graph h).degree u = 2 := by
  change (SimpleGraph.cycleGraph (2 * h)).degree u = 2
  generalize hn : 2 * h = n at u ⊢
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
  exact SimpleGraph.cycleGraph_degree_three_le

private theorem ringDist_cast (h : ℕ) (u v : Fin (2 * h)) :
    (ringDist h u v : ℝ) = ThetaMetric.dist h (lane h) (pos h) u v := by
  have hu : u.val < 2 * h := u.isLt
  have hv : v.val < 2 * h := v.isLt
  by_cases huh : u.val ≤ h <;> by_cases hvh : v.val ≤ h
  · have hd : Nat.dist u.val v.val ≤ h := by
      simp only [Nat.dist]
      omega
    have hmin : Nat.dist u.val v.val ≤ 2 * h - Nat.dist u.val v.val := by omega
    simp [ringDist, ThetaMetric.dist, lane, pos, huh, hvh, min_eq_left hmin]
  · have huv : u.val < v.val := by omega
    have hd : Nat.dist u.val v.val = v.val - u.val := by
      simp [Nat.dist]
      omega
    have hleft : u.val + (2 * h - v.val) = 2 * h - (v.val - u.val) := by omega
    have hright : 2 * h - u.val - (2 * h - v.val) = v.val - u.val := by omega
    have hsub : v.val - u.val ≤ 2 * h := by omega
    have hdR : ((v.val - u.val : ℕ) : ℝ) = v.val - u.val := by
      rw [Nat.cast_sub (Nat.le_of_lt huv)]
    simp [ringDist, ThetaMetric.dist, lane, pos, huh, hvh, hd,
      Nat.cast_sub hsub]
    rw [min_comm ((v.val - u.val : ℕ) : ℝ)]
    congr 1
    linarith
  · have huv : v.val < u.val := by omega
    have hd : Nat.dist u.val v.val = u.val - v.val := by
      simp [Nat.dist]
      omega
    have hleft : (2 * h - u.val) + v.val = 2 * h - (u.val - v.val) := by omega
    have hright : 2 * h - (2 * h - u.val) - v.val = u.val - v.val := by omega
    have hsub : u.val - v.val ≤ 2 * h := by omega
    have hdR : ((u.val - v.val : ℕ) : ℝ) = u.val - v.val := by
      rw [Nat.cast_sub (Nat.le_of_lt huv)]
    simp [ringDist, ThetaMetric.dist, lane, pos, huh, hvh, hd,
      Nat.cast_sub hsub]
    rw [min_comm ((u.val - v.val : ℕ) : ℝ)]
    congr 1
    linarith
  · have hd : Nat.dist u.val v.val ≤ h := by
      simp only [Nat.dist]
      omega
    have hpos : Nat.dist (2 * h - u.val) (2 * h - v.val) = Nat.dist u.val v.val := by
      simp only [Nat.dist]
      omega
    have hmin : Nat.dist u.val v.val ≤ 2 * h - Nat.dist u.val v.val := by omega
    simp [ringDist, ThetaMetric.dist, lane, pos, huh, hvh, hpos, min_eq_left hmin]

private theorem ringDist_triangle (h : ℕ) (u v w : Fin (2 * h)) :
    ringDist h u w ≤ ringDist h u v + ringDist h v w := by
  have hp (x : Fin (2 * h)) : pos h x ≤ h := by
    simp only [pos]
    split <;> omega
  have ht := ThetaMetric.dist_triangle h (lane h) (pos h) hp u v w
  rw [← ringDist_cast h u w, ← ringDist_cast h u v,
    ← ringDist_cast h v w] at ht
  exact_mod_cast ht

private theorem ringDist_symm (h : ℕ) (u v : Fin (2 * h)) :
    ringDist h u v = ringDist h v u := by
  simp [ringDist, Nat.dist_comm]

private theorem ringDist_eq_one_of_sub (h : ℕ) (hz : 3 ≤ h)
    {u v : Fin (2 * h)} (hs : (u - v).val = 1) : ringDist h u v = 1 := by
  by_cases hvu : v ≤ u
  · have hsub := Fin.sub_val_of_le hvu
    rw [hsub] at hs
    have hd : Nat.dist u.val v.val = 1 := by
      simp only [Nat.dist]
      omega
    simp [ringDist, hd]
    omega
  · have huv : u < v := lt_of_not_ge hvu
    have hsub := Fin.coe_sub_iff_lt.mpr huv
    rw [hsub] at hs
    have hd : Nat.dist u.val v.val = 2 * h - 1 := by
      simp only [Nat.dist]
      omega
    simp [ringDist, hd]
    omega

private theorem edge_ringDist (h : ℕ) (hz : 3 ≤ h) {u v : Fin (2 * h)}
    (huv : (graph h).Adj u v) : ringDist h u v = 1 := by
  rw [SimpleGraph.cycleGraph_adj'] at huv
  rcases huv with huv | huv
  · exact ringDist_eq_one_of_sub h hz huv
  · rw [ringDist_symm h u v]
    exact ringDist_eq_one_of_sub h hz huv

private theorem ringDist_le_walk_length (h : ℕ) (hz : 3 ≤ h) {u v : Fin (2 * h)}
    (q : (graph h).Walk u v) : ringDist h u v ≤ q.length := by
  induction q with
  | nil => simp [ringDist]
  | @cons x y z hxy q ih =>
    have hedge := edge_ringDist h hz hxy
    have htri := ringDist_triangle h x y z
    simp only [SimpleGraph.Walk.length_cons, hedge] at htri ⊢
    omega

private theorem path_adj (h : ℕ) {u v : Fin (2 * h)}
    (huv : u.val + 1 = v.val ∨ v.val + 1 = u.val) : (graph h).Adj u v :=
  SimpleGraph.pathGraph_le_cycleGraph ((SimpleGraph.pathGraph_adj).mpr huv)

private theorem wrap_adj (h : ℕ) (_hz : 3 ≤ h)
    (u v : Fin (2 * h)) (hu : u.val = 0) (hv : v.val + 1 = 2 * h) :
    (graph h).Adj u v := by
  rw [SimpleGraph.cycleGraph_adj']
  left
  have huv : u < v := by omega
  rw [Fin.coe_sub_iff_lt.mpr huv]
  omega

private theorem exists_step (h : ℕ) (hz : 3 ≤ h) {u v : Fin (2 * h)}
    (hd : 0 < ringDist h u v) :
    ∃ w : Fin (2 * h), (graph h).Adj u w ∧ ringDist h w v = ringDist h u v - 1 := by
  have hu : u.val < 2 * h := u.isLt
  have hv : v.val < 2 * h := v.isLt
  by_cases hdirect : Nat.dist u.val v.val ≤ 2 * h - Nat.dist u.val v.val
  · by_cases huv : u.val < v.val
    · let w : Fin (2 * h) := ⟨u.val + 1, by omega⟩
      have hdist : Nat.dist u.val v.val = v.val - u.val := by
        rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt huv)]
      have hnewDist : Nat.dist w.val v.val = Nat.dist u.val v.val - 1 := by
        simp only [w, hdist, Nat.dist]
        omega
      have hnewDirect : Nat.dist w.val v.val ≤ 2 * h - Nat.dist w.val v.val := by
        omega
      refine ⟨w, path_adj h (Or.inl rfl), ?_⟩
      rw [show ringDist h u v = Nat.dist u.val v.val by
        simp [ringDist, min_eq_left hdirect]]
      rw [show ringDist h w v = Nat.dist w.val v.val by
        simp [ringDist, min_eq_left hnewDirect], hnewDist]
    · by_cases hvu : v.val < u.val
      · let w : Fin (2 * h) := ⟨u.val - 1, by omega⟩
        have hdist : Nat.dist u.val v.val = u.val - v.val := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hvu)]
        have hnewDist : Nat.dist w.val v.val = Nat.dist u.val v.val - 1 := by
          simp only [w, hdist, Nat.dist]
          omega
        have hnewDirect : Nat.dist w.val v.val ≤ 2 * h - Nat.dist w.val v.val := by
          omega
        refine ⟨w, path_adj h (Or.inr (by dsimp only [w]; omega)), ?_⟩
        rw [show ringDist h u v = Nat.dist u.val v.val by
          simp [ringDist, min_eq_left hdirect]]
        rw [show ringDist h w v = Nat.dist w.val v.val by
          simp [ringDist, min_eq_left hnewDirect], hnewDist]

      · have heq : u = v := Fin.ext (by omega)
        subst v
        simp [ringDist] at hd
  · have hcomp : 2 * h - Nat.dist u.val v.val ≤ Nat.dist u.val v.val :=
      Nat.le_of_not_ge hdirect
    by_cases huv : u.val < v.val
    · by_cases hu0 : 0 < u.val
      · let w : Fin (2 * h) := ⟨u.val - 1, by omega⟩
        have hdist : Nat.dist u.val v.val = v.val - u.val := by
          rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt huv)]
        have hnewDist : Nat.dist w.val v.val = Nat.dist u.val v.val + 1 := by
          simp only [w, hdist, Nat.dist]
          omega
        have hnewComp : 2 * h - Nat.dist w.val v.val =
            (2 * h - Nat.dist u.val v.val) - 1 := by omega
        have hnewRight : 2 * h - Nat.dist w.val v.val ≤ Nat.dist w.val v.val := by
          omega
        refine ⟨w, path_adj h (Or.inr (by dsimp only [w]; omega)), ?_⟩
        rw [show ringDist h u v = 2 * h - Nat.dist u.val v.val by
          simp [ringDist, min_eq_right hcomp]]
        rw [show ringDist h w v = 2 * h - Nat.dist w.val v.val by
          simp [ringDist, min_eq_right hnewRight], hnewComp]
      · let w : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
        have hu_zero : u.val = 0 := by omega
        have hdist : Nat.dist u.val v.val = v.val := by simp [hu_zero, Nat.dist]
        have hnewDist : Nat.dist w.val v.val =
            (2 * h - Nat.dist u.val v.val) - 1 := by
          simp only [w, hdist, Nat.dist]
          omega
        have hnewDirect : Nat.dist w.val v.val ≤ 2 * h - Nat.dist w.val v.val := by
          omega
        refine ⟨w, wrap_adj h hz u w hu_zero (by dsimp only [w]; omega), ?_⟩
        rw [show ringDist h u v = 2 * h - Nat.dist u.val v.val by
          simp [ringDist, min_eq_right hcomp]]
        rw [show ringDist h w v = Nat.dist w.val v.val by
          simp [ringDist, min_eq_left hnewDirect], hnewDist]

    · have hvu : v.val < u.val := by
        by_contra hn
        have heq : u = v := Fin.ext (by omega)
        subst v
        simp [ringDist] at hd
      by_cases hulast : u.val + 1 < 2 * h
      · let w : Fin (2 * h) := ⟨u.val + 1, hulast⟩
        have hdist : Nat.dist u.val v.val = u.val - v.val := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hvu)]
        have hnewDist : Nat.dist w.val v.val = Nat.dist u.val v.val + 1 := by
          simp only [w, hdist, Nat.dist]
          omega
        have hnewComp : 2 * h - Nat.dist w.val v.val =
            (2 * h - Nat.dist u.val v.val) - 1 := by omega
        have hnewRight : 2 * h - Nat.dist w.val v.val ≤ Nat.dist w.val v.val := by
          omega
        refine ⟨w, path_adj h (Or.inl rfl), ?_⟩
        rw [show ringDist h u v = 2 * h - Nat.dist u.val v.val by
          simp [ringDist, min_eq_right hcomp]]
        rw [show ringDist h w v = 2 * h - Nat.dist w.val v.val by
          simp [ringDist, min_eq_right hnewRight], hnewComp]
      · let w : Fin (2 * h) := ⟨0, by omega⟩
        have hu_last : u.val + 1 = 2 * h := by omega
        have hdist : Nat.dist u.val v.val = u.val - v.val := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hvu)]
        have hnewDist : Nat.dist w.val v.val =
            (2 * h - Nat.dist u.val v.val) - 1 := by
          simp only [w, hdist, Nat.dist]
          omega
        have hnewDirect : Nat.dist w.val v.val ≤ 2 * h - Nat.dist w.val v.val := by
          omega
        refine ⟨w, (graph h).symm (wrap_adj h hz w u (by simp [w]) hu_last), ?_⟩
        rw [show ringDist h u v = 2 * h - Nat.dist u.val v.val by
          simp [ringDist, min_eq_right hcomp]]
        rw [show ringDist h w v = Nat.dist w.val v.val by
          simp [ringDist, min_eq_left hnewDirect], hnewDist]

private theorem ringDist_zero (h : ℕ) {u v : Fin (2 * h)}
    (hd : ringDist h u v = 0) : u = v := by
  have hdist : Nat.dist u.val v.val < 2 * h := by
    simp only [Nat.dist]
    omega
  have hz : Nat.dist u.val v.val = 0 := by
    unfold ringDist at hd
    omega
  apply Fin.ext
  simp only [Nat.dist] at hz
  omega

private theorem exists_walk (h : ℕ) (hz : 3 ≤ h) : ∀ d : ℕ, ∀ u v : Fin (2 * h),
    ringDist h u v = d → ∃ q : (graph h).Walk u v, q.length ≤ d := by
  intro d
  induction d with
  | zero =>
      intro u v hd
      have huv := ringDist_zero h hd
      subst v
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
      intro u v hd
      obtain ⟨w, huw, hwv⟩ := exists_step h hz (u := u) (v := v) (by omega)
      obtain ⟨q, hq⟩ := ih w v (by omega)
      exact ⟨SimpleGraph.Walk.cons huw q, by
        simp only [SimpleGraph.Walk.length_cons]
        omega⟩

/-- The graph distance is the shorter circular distance. -/
theorem distance (h : ℕ) (hz : 3 ≤ h) (u v : Fin (2 * h)) :
    ((graph h).dist u v : ℝ) =
      min (Nat.dist u.val v.val : ℝ) ((2 * h - Nat.dist u.val v.val : ℕ) : ℝ) := by
  obtain ⟨q, hq⟩ := exists_walk h hz (ringDist h u v) u v rfl
  have hle : (graph h).dist u v ≤ ringDist h u v :=
    (SimpleGraph.dist_le q).trans hq
  obtain ⟨p, hp⟩ := (connected h hz).exists_walk_length_eq_dist u v
  have hge : ringDist h u v ≤ (graph h).dist u v :=
    hp ▸ ringDist_le_walk_length h hz p
  have heq : (graph h).dist u v = ringDist h u v := le_antisymm hle hge
  rw [heq]
  exact_mod_cast rfl

/-- The graph distance is the folded two-rail distance. -/
theorem distance_theta (h : ℕ) (hz : 3 ≤ h) (u v : Fin (2 * h)) :
    ((graph h).dist u v : ℝ) = ThetaMetric.dist h (lane h) (pos h) u v := by
  rw [distance h hz, ← ringDist_cast h u v]
  exact_mod_cast rfl

#print axioms connected
#print axioms degree_two
#print axioms distance
#print axioms distance_theta

end RingGap
