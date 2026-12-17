import StretchRails
import RankObstruction

/-!
Small boundary offsets give different values.
These values identify vertices with the same rail coordinate.
-/

namespace StripGap

open Finset TSPRealTours

/-- A boundary vertex gets a different offset below one. -/
noncomputable def off {n : ℕ} (h : ℕ) (p : Fin n → ℕ) (u : Fin n) : ℝ :=
  if p u = 0 ∨ p u = h then (u.val : ℝ) / (n + 1) else 0

/-- Each offset is nonnegative. -/
theorem off_nonneg {n h : ℕ} (p : Fin n → ℕ) (u : Fin n) :
    0 ≤ off h p u := by
  unfold off
  split_ifs
  · positivity
  · exact le_rfl

/-- Each offset is less than one. -/
theorem off_lt_one {n h : ℕ} (p : Fin n → ℕ) (u : Fin n) :
    off h p u < 1 := by
  unfold off
  split_ifs
  · rw [div_lt_one (by positivity)]
    exact_mod_cast (show u.val < n + 1 by omega)
  · norm_num

/-- The rail coordinate and its offset identify the vertex. -/
theorem coordinate_injective {n h : ℕ} (hh : 3 ≤ h) (p : Fin n → ℕ)
    (lane : Fin n → Fin 3) (hp : ∀ u, p u ≤ h)
    (hu : StretchRails.InteriorUnique h lane p) :
    Function.Injective (fun u => (lane u, (p u : ℝ) + off h p u)) := by
  intro u v huv
  have hlane : lane u = lane v := congrArg Prod.fst huv
  have hcoord : (p u : ℝ) + off h p u = (p v : ℝ) + off h p v :=
    congrArg Prod.snd huv
  have hp_eq : p u = p v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (p u : ℝ) + 1 ≤ (p v : ℝ) := by exact_mod_cast hlt
      linarith only [hcoord, hstep, off_nonneg (h := h) p v, off_lt_one (h := h) p u]
    · have hstep : (p v : ℝ) + 1 ≤ (p u : ℝ) := by exact_mod_cast hgt
      linarith only [hcoord, hstep, off_nonneg (h := h) p u, off_lt_one (h := h) p v]
  by_cases hb : p u = 0 ∨ p u = h
  · have hb' : p v = 0 ∨ p v = h := hp_eq ▸ hb
    have hoff0 : off h p u = off h p v := by
      rw [hp_eq] at hcoord
      exact add_left_cancel hcoord
    have hoff : (u.val : ℝ) / (n + 1) = (v.val : ℝ) / (n + 1) := by
      simpa only [off, if_pos hb, if_pos hb'] using hoff0
    have hval : (u.val : ℝ) = v.val := (div_left_inj' (by positivity)).mp hoff
    exact Fin.ext (by exact_mod_cast hval)
  · apply hu u v
    · omega
    · have := hp u
      omega
    · exact hlane
    · exact hp_eq

/-- The total offset is at most the boundary count. -/
theorem sum_off_le_boundaryCount {n h : ℕ} (p : Fin n → ℕ) :
    ∑ u, off h p u ≤ (StretchRails.boundaryCount h p : ℝ) := by
  calc
    ∑ u, off h p u ≤ ∑ u : Fin n, if p u = 0 ∨ p u = h then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro u hu
      by_cases hb : p u = 0 ∨ p u = h
      · simp only [hb, if_true]
        exact (off_lt_one (h := h) p u).le
      · simp only [off, hb, if_false]
        exact le_rfl
    _ = (StretchRails.boundaryCount h p : ℝ) := by
      simpa only [StretchRails.boundaryCount] using
        (Finset.sum_boole (fun u : Fin n => p u = 0 ∨ p u = h) univ)

/-- The offset adds at most two times the boundary count to a tour. -/
theorem pathCost_le_add_boundaryCount {n h : ℕ} (p : Fin n → ℕ)
    (c c' : Fin n → Fin n → ℝ) (a : Fin n) (xs : List (Fin n))
    (ht : IsTour a xs)
    (hc : ∀ u v, c u v ≤ c' u v + off h p u + off h p v) :
    pathCost c a xs a ≤
      pathCost c' a xs a + 2 * (StretchRails.boundaryCount h p : ℝ) := by
  refine le_trans (pathCost_mono c (fun u v => off h p u + off h p v + c' u v)
    (fun u v => by dsimp only; linarith [hc u v]) a xs a) ?_
  rw [RankObstruction.pathCost_add_potential c' (off h p) ht,add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_off_le_boundaryCount p) (by norm_num)) _

#print axioms off_nonneg
#print axioms off_lt_one
#print axioms coordinate_injective
#print axioms sum_off_le_boundaryCount
#print axioms pathCost_le_add_boundaryCount

end StripGap
