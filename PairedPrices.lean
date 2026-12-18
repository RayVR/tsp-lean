import FloorShift

/-!
# Prices on a line

Two functions with values in ℝ give a directed lower bound on the edge costs.
Their difference gives the degree contribution.
Their sum gives the coordinate on a line.
-/

namespace FractionalCuts
open Finset MeasureTheory CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem SubtourFeasible.span (hx : SubtourFeasible x) (z : V → ℝ) (s t : V) :
    2 * (z t - z s) ≤ objective (fun a b => |z a - z b|) x := by
  by_cases h : z t ≤ z s
  · refine le_trans (b := (0:ℝ)) (by linarith) ?_
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hx.nonneg a b))
  obtain ⟨a,_,ha⟩ := exists_min_image univ z ⟨s,mem_univ _⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ z ⟨t,mem_univ _⟩
  let d := z b - z a
  have hd : 0 < d := by dsimp [d]; linarith [ha s (mem_univ _),hb t (mem_univ _)]
  let g (v : V) := (z v - z a) / d
  have hg (v : V) : g v ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr (ha v (mem_univ _))) hd.le,
      (div_le_one hd).mpr (sub_le_sub (hb v (mem_univ _)) le_rfl)⟩
  have hi := height_integral x hx.symm g hg
  have hlevel (r : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1) : 2 ≤ cutWeight x (heightSet g r) := by
    apply hx.subtour
    · exact ⟨a,mem_filter.mpr ⟨mem_univ a,by simpa [g] using hr.1⟩⟩
    intro hset
    have hm : b ∈ heightSet g r := hset.symm ▸ mem_univ _
    have hle := (mem_filter.mp hm).2
    have hgb : g b = 1 := div_self hd.ne'
    exact not_le.mpr hr.2 (hgb ▸ hle)
  have hcost := setIntegral_mono_on (unit_constant 2).1 hi.1 measurableSet_Ico hlevel
  rw [(unit_constant 2).2,hi.2] at hcost
  have he : (fun i j => |z i - z j|) = fun i j => d * |g i - g j| := by
    funext i j
    rw [show g i - g j = (z i - z j) / d by
      unfold g
      rw [← sub_div]
      ring,abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']
  rw [he,objective_mul]
  have hspan : z t - z s ≤ d := sub_le_sub (hb t (mem_univ _)) (ha s (mem_univ _))
  linarith [mul_le_mul_of_nonneg_left hcost hd.le]

/-- The endpoint prices and one difference give a lower bound on each subtour point. -/
theorem SubtourFeasible.difference (hx : SubtourFeasible x) (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a) (u v : V → ℝ)
    (hb : ∀ a b, a ≠ b → u a - v b ≤ c a b) (s t : V) :
    (∑ i, (u i - v i)) + (u t + v t) - (u s + v s) ≤ objective c x := by
  let p := fun a => (u a - v a) / 2
  let z := fun a => u a + v a
  have hl : objective (fun a b => p a + p b + (1 / 2) * |z a - z b|) x ≤
      objective c x := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · subst b
      simp [hx.diag_zero]
    apply mul_le_mul_of_nonneg_right _ (hx.nonneg a b)
    have h1 := hb a b hab
    have h2 := hb b a (Ne.symm hab)
    rw [hs b a] at h2
    dsimp only [p,z]
    rw [abs_eq_max_neg,max_def]
    split <;> linarith
  rw [objective_add,objective_potential hx.symm hx.row_sum,objective_mul] at hl
  have he : 2 * (∑ i, p i) = ∑ i, (u i - v i) := by
    simp only [p,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at hl
  have hd := hx.span z s t
  change _ + z t - z s ≤ _
  linarith only [hd,hl]

#print axioms SubtourFeasible.span
#print axioms SubtourFeasible.difference
end
end FractionalCuts
