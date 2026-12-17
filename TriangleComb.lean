import SubtourMoments

namespace LiftedSubtour
open Finset LiteralLifting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {m : Finset (V × V) → ℝ}

private theorem feasible.three_at_vertex {q : ℝ} {x : V → V → ℝ} (h : feasible q x)
    (a : V) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    x a u + x a v + x a w ≤ 2*q := by
  have he : (∑ b ∈ ({u,v,w} : Finset V), x a b) ≤ ∑ b, x a b :=
    sum_le_univ_sum_of_nonneg (fun b => h.nonneg_x a b)
  rw [h.row_sum] at he
  simpa only [sum_insert (show u ∉ ({v,w} : Finset V) by simp [huv,huw]),
    sum_insert (show v ∉ ({w} : Finset V) by simp [hvw]),sum_singleton,add_assoc] using he

/-- Fix one handle edge. With that edge, use the degrees at its two endpoints.
Without that edge, use the degree at the third vertex. -/
theorem feasible.comb_of_fixed {q : ℝ} {x : V → V → ℝ} (h : feasible q x)
    {a b c u v w : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u ∉ ({a,b,c} : Finset V)) (hv : v ∉ ({a,b,c} : Finset V))
    (hw : w ∉ ({a,b,c} : Finset V)) (he : x a b = 0 ∨ x a b = q) :
    x a b + x a c + x b c + x a u + x b v + x c w ≤ 4*q := by
  simp only [mem_insert,mem_singleton,not_or] at hu hv hw
  rcases he with he|he
  · have hc := h.three_at_vertex c hab (Ne.symm hw.1) (Ne.symm hw.2.1)
    rw [h.symm c a,h.symm c b] at hc
    linarith only [h.le_q a u,h.le_q b v,hc,he]
  · have ha := h.three_at_vertex a hbc (Ne.symm hu.2.1) (Ne.symm hu.2.2)
    have hb := h.three_at_vertex b hac (Ne.symm hv.1) (Ne.symm hv.2.2)
    rw [h.symm b a] at hb
    linarith only [h.le_q c w,ha,hb,he]

/-- One signed test level proves the three-tooth comb inequality. -/
theorem Signed.triangle_comb (h : Signed 1 m)
    {a b c u v w : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u ∉ ({a,b,c} : Finset V)) (hv : v ∉ ({a,b,c} : Finset V))
    (hw : w ∉ ({a,b,c} : Finset V)) :
    m {(a,b)} + m {(a,c)} + m {(b,c)} +
      m {(a,u)} + m {(b,v)} + m {(c,w)} ≤ 4 := by
  have hp := (h.positive {(a,b)} (by simp)).comb_of_fixed hab hac hbc hu hv hw
    (Or.inr (by simp))
  have hn := (h.tests ∅ [(a,b)] (by simp)).comb_of_fixed hab hac hbc hu hv hw
    (Or.inl (by simp [eval]))
  simp only [eval,insert_empty_eq,insert_idem,h.normalized] at hp hn
  simp only [Finset.pair_comm (a,b)] at hn
  linarith

#print axioms feasible.comb_of_fixed
#print axioms Signed.triangle_comb
end LiftedSubtour
