import ChordSchedule
import ChordWalk

/-!
# A unit chord preserves the list of walks

The two edges at the corner have weight one half. The center also has a unit edge.
Each walk keeps all unit edges. The construction can continue at a new corner.
-/

namespace ChordLift

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {k : ℕ} {f : Fin (3*k) → V → V → ℕ} {m a b : V}

theorem Cover.expand_bound (hf : Cover x k f) {l r t : Fin (3*k) → ℕ}
    (hl : (∑ j, l j) ≤ 2*k) (hr : (∑ j, r j) ≤ 2*k) (ht : (∑ j, t j) ≤ 4*k)
    (u v : V ⊕ Bool) :
    ((∑ j, expand m a b (f j) (l j) (r j) (t j) u v : ℕ) : ℝ) ≤
      4 * k * expand m a b x (1/2) (1/2) 1 u v := by
  have haux (z : Fin (3*k) → ℕ) (hz : (∑ j, z j) ≤ 2*k) :
      ((∑ j, z j : ℕ) : ℝ) ≤ 4 * k * (1/2) := by
    rw [show 4 * (k : ℝ) * (1/2) = 2*k by ring]
    exact_mod_cast hz
  have hq : ((∑ j, t j : ℕ) : ℝ) ≤ 4 * k * 1 := by
    rw [mul_one]
    exact_mod_cast ht
  have hl' := haux l hl
  have hr' := haux r hr
  have hz : ((∑ _ : Fin (3*k), 0 : ℕ) : ℝ) ≤ 4 * k * 0 := by simp
  rcases u with u | d <;> rcases v with v | e
  · simp only [expand]
    split_ifs
    · exact hz
    exact hf.bound u v
  · by_cases hu : u = m
    · cases e <;> simp only [expand,hu,if_true,if_false,Bool.false_eq_true]
      · exact hl'
      exact hr'
    simp only [expand, if_neg hu]
    by_cases he : u = (if e then b else a)
    · simpa only [if_pos he] using hf.bound u m
    simpa only [if_neg he] using hz
  · by_cases hv : v = m
    · cases d <;> simp only [expand,hv,if_true,if_false,Bool.false_eq_true]
      · exact hl'
      exact hr'
    simp only [expand,if_neg hv]
    by_cases he : v = (if d then b else a)
    · simpa only [if_pos he] using hf.bound m v
    simpa only [if_neg he] using hz
  · by_cases hd : d = e
    · simpa only [expand,if_pos hd] using hz
    simpa only [expand,if_neg hd] using hq

theorem Cover.expand_unit (hf : Cover x k f) (j : Fin (3*k)) (l r t : ℕ) (ht : 0 < t)
    (u v : V ⊕ Bool) (hu : expand m a b x (1/2) (1/2) 1 u v = 1) :
    0 < expand m a b (f j) l r t u v := by
  cases u <;> cases v <;> simp only [expand] at hu ⊢ <;> split_ifs at hu ⊢ <;>
    first | exact hf.unit j _ _ hu | exact ht | norm_num at hu

/-- No replication of the list is necessary. -/
theorem Cover.insert (hf : Cover x k f) (hx : SubtourFeasible x) (h : Corner m a b)
    (ha : x m a = 1/2) (hb : x m b = 1/2) (hu : ∃ u, x m u = 1) :
    ∃ g, Cover (expand m a b x (1/2) (1/2) 1) k g := by
  obtain ⟨l,r,t,ht,hlr,hea,heb,hl,hr,htt⟩ :=
    schedule (fun j => f j m a) (fun j => f j m b) (hf.half ha) (hf.half hb)
      (hf.different hx h ha hb hu)
  exact ⟨fun j => expand m a b (f j) (l j) (r j) (t j),
    fun j => expand_symm (hf.symm j),
    fun j => hf.expanded_cut hx h j (ht j) (hlr j) (hea j) (heb j),
    hf.expand_bound hl hr htt,
    fun j => hf.expand_unit j (l j) (r j) (t j) (ht j)⟩

#print axioms Cover.insert

end
end ChordLift
