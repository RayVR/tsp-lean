import ThetaMetric
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
Three finite rails meet in a triangle at each end.
The graph distance is the rail pseudometric plus one for a rail change.
-/

namespace CappedRails

/-- A city records its rail and its position. -/
abbrev City (h : ℕ) := Fin 3 × Fin (h + 1)

/-- The rail distance includes one edge for a rail change. -/
private def cappedDist (h : ℕ) (u v : City h) : ℕ :=
  if u.1 = v.1 then Nat.dist u.2.val v.2.val
  else min (u.2.val + v.2.val) (2 * h - u.2.val - v.2.val) + 1

/-- Rail edges join adjacent positions. End edges join different rails. -/
def graph (h : ℕ) : SimpleGraph (City h) where
  Adj u v :=
    (u.1 = v.1 ∧ Nat.dist u.2.val v.2.val = 1) ∨
    (u.1 ≠ v.1 ∧ u.2.val = v.2.val ∧ (u.2.val = 0 ∨ u.2.val = h))
  symm u v huv := by
    rcases huv with ⟨hl, hp⟩ | ⟨hl, hp, he⟩
    · exact Or.inl ⟨hl.symm, by simpa [Nat.dist_comm] using hp⟩
    · exact Or.inr ⟨hl.symm, hp.symm, by simpa [hp] using he⟩
  loopless u hu := by
    rcases hu with hu | hu
    · simpa using hu.2
    · exact hu.1 rfl

/-- This equivalence gives the two kinds of graph edges. -/
theorem adj_iff (h : ℕ) {u v : City h} :
    (graph h).Adj u v ↔
      (u.1 = v.1 ∧ Nat.dist u.2.val v.2.val = 1) ∨
      (u.1 ≠ v.1 ∧ u.2.val = v.2.val ∧ (u.2.val = 0 ∨ u.2.val = h)) :=
  Iff.rfl

private theorem cappedDist_cast (h : ℕ) (u v : City h) :
    (cappedDist h u v : ℝ) =
      ThetaMetric.dist h Prod.fst (fun x : City h => x.2.val) u v +
        if u.1 = v.1 then 0 else 1 := by
  have hu : u.2.val ≤ h := by omega
  have hv : v.2.val ≤ h := by omega
  by_cases huv : u.1 = v.1
  · simp [cappedDist, ThetaMetric.dist, huv]
  · have hsub1 : u.2.val ≤ 2 * h := by omega
    have hsub2 : v.2.val ≤ 2 * h - u.2.val := by omega
    simp only [cappedDist, ThetaMetric.dist, huv, ↓reduceIte, Nat.cast_add,
      Nat.cast_min, Nat.cast_one]
    congr 2
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    push_cast
    rfl

private theorem cappedDist_triangle (h : ℕ) (u v w : City h) :
    cappedDist h u w ≤ cappedDist h u v + cappedDist h v w := by
  have hp (x : City h) : x.2.val ≤ h := by omega
  have htheta := ThetaMetric.dist_triangle h Prod.fst
    (fun x : City h => x.2.val) hp u v w
  have hlane : (if u.1 = w.1 then (0 : ℝ) else 1) ≤
      (if u.1 = v.1 then 0 else 1) + (if v.1 = w.1 then 0 else 1) := by
    by_cases huw : u.1 = w.1
    · simp [huw]
      positivity
    by_cases huv : u.1 = v.1
    · have hvw : v.1 ≠ w.1 := by simpa [huv] using huw
      simp [huw, huv, hvw]
    · simp [huw, huv]
      positivity
  have hreal : (cappedDist h u w : ℝ) ≤
      (cappedDist h u v : ℝ) + cappedDist h v w := by
    rw [cappedDist_cast h u w, cappedDist_cast h u v, cappedDist_cast h v w]
    linarith
  exact_mod_cast hreal

private theorem adj_iff_cappedDist_one (h : ℕ) {u v : City h} :
    (graph h).Adj u v ↔ cappedDist h u v = 1 := by
  constructor
  · rintro (⟨hl, hp⟩ | ⟨hl, hp, he⟩)
    · simp [cappedDist, hl, hp]
    · rcases he with h0 | hh
      · have hv0 : v.2.val = 0 := hp.symm.trans h0
        simp [cappedDist, hl, h0, hv0]
      · have hvh : v.2.val = h := hp.symm.trans hh
        simp only [cappedDist, hl, ↓reduceIte, hh, hvh]
        omega
  · intro hd
    by_cases hl : u.1 = v.1
    · exact Or.inl ⟨hl, by simpa [cappedDist, hl] using hd⟩
    · have hu : u.2.val ≤ h := by omega
      have hv : v.2.val ≤ h := by omega
      by_cases hleft : u.2.val + v.2.val ≤ 2 * h - u.2.val - v.2.val
      · have hz : u.2.val = 0 ∧ v.2.val = 0 := by
          have hsum : u.2.val + v.2.val + 1 = 1 := by
            simpa only [cappedDist, hl, ↓reduceIte, min_eq_left hleft] using hd
          omega
        exact Or.inr ⟨hl, hz.1.trans hz.2.symm, Or.inl hz.1⟩
      · have hright : 2 * h - u.2.val - v.2.val ≤ u.2.val + v.2.val :=
          Nat.le_of_not_ge hleft
        have hz : u.2.val = h ∧ v.2.val = h := by
          have hzero : 2 * h - u.2.val - v.2.val + 1 = 1 := by
            simpa only [cappedDist, hl, ↓reduceIte, min_eq_right hright] using hd
          omega
        exact Or.inr ⟨hl, hz.1.trans hz.2.symm, Or.inr hz.1⟩

private theorem cappedDist_zero (h : ℕ) {u v : City h} (hd : cappedDist h u v = 0) :
    u = v := by
  by_cases hl : u.1 = v.1
  · have hp : u.2.val = v.2.val := by
      have hd' : Nat.dist u.2.val v.2.val = 0 := by
        simpa only [cappedDist, hl, ↓reduceIte] using hd
      simp only [Nat.dist] at hd'
      omega
    apply Prod.ext hl
    exact Fin.ext hp
  · simp [cappedDist, hl] at hd

private theorem cappedDist_le_walk_length (h : ℕ) {u v : City h}
    (q : (graph h).Walk u v) : cappedDist h u v ≤ q.length := by
  induction q with
  | nil => simp [cappedDist]
  | @cons x y z hadj q ih =>
    have hxy : cappedDist h x y = 1 := (adj_iff_cappedDist_one h).mp hadj
    have htri := cappedDist_triangle h x y z
    simp only [SimpleGraph.Walk.length_cons, hxy] at htri ⊢
    omega

private theorem exists_step (h : ℕ) {u v : City h} (hd : 2 ≤ cappedDist h u v) :
    ∃ w : City h, (graph h).Adj u w ∧
      cappedDist h w v = cappedDist h u v - 1 := by
  have hu : u.2.val ≤ h := by omega
  have hv : v.2.val ≤ h := by omega
  by_cases hl : u.1 = v.1
  · by_cases hlt : u.2.val < v.2.val
    · let w : City h := (u.1, ⟨u.2.val + 1, by omega⟩)
      refine ⟨w, (adj_iff_cappedDist_one h).mpr ?_, ?_⟩
      · simp [cappedDist, w, Nat.dist]
      · simp [cappedDist, w, hl, Nat.dist]
        omega
    · have hgt : v.2.val + 2 ≤ u.2.val := by
        simp [cappedDist, hl, Nat.dist] at hd
        omega
      let w : City h := (u.1, ⟨u.2.val - 1, by omega⟩)
      refine ⟨w, (adj_iff_cappedDist_one h).mpr ?_, ?_⟩
      · simp [cappedDist, w, Nat.dist]
        omega
      · simp [cappedDist, w, hl, Nat.dist]
        omega
  · by_cases hleft : u.2.val + v.2.val ≤ 2 * h - u.2.val - v.2.val
    · by_cases hu0 : 0 < u.2.val
      · let w : City h := (u.1, ⟨u.2.val - 1, by omega⟩)
        refine ⟨w, (adj_iff_cappedDist_one h).mpr ?_, ?_⟩
        · simp [cappedDist, w, Nat.dist]
          omega
        · have hwv : w.1 ≠ v.1 := by simpa [w] using hl
          simp [cappedDist, w, hl, hwv, min_eq_left hleft]
          omega
      · let w : City h := (v.1, ⟨0, Nat.succ_pos h⟩)
        have hu_zero : u.2.val = 0 := by omega
        have hleft' : v.2.val ≤ 2 * h - v.2.val := by
          simpa only [hu_zero, zero_add, Nat.sub_zero] using hleft
        refine ⟨w, (adj_iff h).mpr ?_, ?_⟩
        · exact Or.inr ⟨hl, by simp [w, hu_zero], Or.inl hu_zero⟩
        · simp [cappedDist, w, hl, hu_zero, min_eq_left hleft,
            min_eq_left hleft', Nat.dist]
    · have hright : 2 * h - u.2.val - v.2.val ≤ u.2.val + v.2.val :=
        Nat.le_of_not_ge hleft
      by_cases huh : u.2.val < h
      · let w : City h := (u.1, ⟨u.2.val + 1, by omega⟩)
        refine ⟨w, (adj_iff_cappedDist_one h).mpr ?_, ?_⟩
        · simp [cappedDist, w, Nat.dist]
        · have hwv : w.1 ≠ v.1 := by simpa [w] using hl
          simp [cappedDist, w, hl, hwv, min_eq_right hright]
          omega
      · let w : City h := (v.1, ⟨h, Nat.lt_succ_self h⟩)
        have hu_h : u.2.val = h := by omega
        refine ⟨w, (adj_iff h).mpr ?_, ?_⟩
        · exact Or.inr ⟨hl, by simp [w, hu_h], Or.inr hu_h⟩
        · simp [cappedDist, w, hl, hu_h, min_eq_right hright, Nat.dist]
          omega

private theorem exists_walk (h : ℕ) : ∀ d : ℕ, ∀ u v : City h,
    cappedDist h u v = d → ∃ q : (graph h).Walk u v, q.length ≤ d := by
  intro d
  induction d with
  | zero =>
      intro u v hd
      have huv := cappedDist_zero h hd
      subst v
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
      intro u v hd
      cases d with
      | zero =>
          have hadj : (graph h).Adj u v :=
            (adj_iff_cappedDist_one h).mpr (by omega)
          exact ⟨hadj.toWalk, by simp⟩
      | succ k =>
          obtain ⟨w, huw, hwv⟩ := exists_step h (u := u) (v := v) (by omega)
          obtain ⟨q, hq⟩ := ih w v (by omega)
          exact ⟨SimpleGraph.Walk.cons huw q, by
            simp only [SimpleGraph.Walk.length_cons]
            omega⟩

/-- The graph is connected. -/
theorem connected (h : ℕ) (_hh : 3 ≤ h) : (graph h).Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨q, _⟩ := exists_walk h (cappedDist h u v) u v rfl
  exact ⟨q⟩

/-- The graph distance is the rail distance plus one for a rail change. -/
theorem distance (h : ℕ) (hh : 3 ≤ h) (u v : City h) :
    ((graph h).dist u v : ℝ) =
      ThetaMetric.dist h Prod.fst (fun x : City h => x.2.val) u v +
        if u.1 = v.1 then 0 else 1 := by
  have hconn := connected h hh
  obtain ⟨q, hq⟩ := exists_walk h (cappedDist h u v) u v rfl
  have hle : (graph h).dist u v ≤ cappedDist h u v :=
    (SimpleGraph.dist_le q).trans hq
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hge : cappedDist h u v ≤ (graph h).dist u v :=
    hp ▸ cappedDist_le_walk_length h p
  have heq : (graph h).dist u v = cappedDist h u v := le_antisymm hle hge
  rw [heq, cappedDist_cast]

#print axioms adj_iff
#print axioms connected
#print axioms distance

end CappedRails
