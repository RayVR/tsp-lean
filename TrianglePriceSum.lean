import TriangleCoin

/-!
# Price bound for triangle covers

Each triangle has three edge prices and three integer charges.
Each charge has a maximum value of 2, and the sum of the three charges has a maximum value of 3.
Each charge multiplies the minimum price of its two adjacent edges.
On each triangle, the sum of these three values is less than or equal to the sum of the three edge prices.
The sum on all triangles and the cover frequency give the total bound.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

private lemma ordered_price_bound {a b c : ℕ} {x y z : ℝ}
    (hc : c ≤ 2) (hs : a + b + c ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (a : ℝ) * x + (b : ℝ) * x + (c : ℝ) * y ≤ x + y + z := by
  have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
  have hs' : (a : ℝ) + (b : ℝ) + (c : ℝ) ≤ 3 := by exact_mod_cast hs
  have h1 : ((a : ℝ) + (b : ℝ) + (c : ℝ)) * x ≤ 3 * x :=
    mul_le_mul_of_nonneg_right hs' hx
  have h2 : (c : ℝ) * (y - x) ≤ 2 * (y - x) :=
    mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hxy)
  linarith

private lemma triangle_local_price {a₀ a₁ a₂ : ℕ} {w₀ w₁ w₂ : ℝ}
    (h₀ : a₀ ≤ 2) (h₁ : a₁ ≤ 2) (h₂ : a₂ ≤ 2) (hs : a₀ + a₁ + a₂ ≤ 3)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    (a₀ : ℝ) * min w₀ w₂ + (a₁ : ℝ) * min w₁ w₀ + (a₂ : ℝ) * min w₂ w₁ ≤
      w₀ + w₁ + w₂ := by
  rcases le_total w₀ w₁ with h01 | h10
  · rcases le_total w₁ w₂ with h12 | h21
    · have h02 := h01.trans h12
      rw [min_eq_left h02, min_eq_right h01, min_eq_right h12]
      exact ordered_price_bound h₂ hs hw₀ h01 h12
    · rcases le_total w₀ w₂ with h02 | h20
      · rw [min_eq_left h02, min_eq_right h01, min_eq_left h21]
        linarith [ordered_price_bound h₂ hs hw₀ h02 h21]
      · have h21' := h20.trans h01
        rw [min_eq_right h20, min_eq_right h01, min_eq_left h21']
        linarith [ordered_price_bound h₁ (by omega : a₀ + a₂ + a₁ ≤ 3) hw₂ h20 h01]
  · rcases le_total w₀ w₂ with h02 | h20
    · have h12 := h10.trans h02
      rw [min_eq_left h02, min_eq_left h10, min_eq_right h12]
      linarith [ordered_price_bound h₀ (by omega : a₁ + a₂ + a₀ ≤ 3) hw₁ h10 h02]
    · rcases le_total w₁ w₂ with h12 | h21
      · rw [min_eq_right h20, min_eq_left h10, min_eq_right h12]
        linarith [ordered_price_bound h₀ (by omega : a₁ + a₂ + a₀ ≤ 3) hw₁ h12 h20]
      · rw [min_eq_right h20, min_eq_left h10, min_eq_left h21]
        linarith [ordered_price_bound h₁ (by omega : a₀ + a₂ + a₁ ≤ 3) hw₂ h21 h10]

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

omit [Nonempty I] in
/-- On a triangle cover, the total charge sum is less than or equal to `(k : ℝ) * ∑ p, w p`. -/
theorem triangle_price_sum
    (htri : ∀ p, R (R (R p)) = p)
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (a : I × Bool → ℕ)
    (hb : ∀ p, a p ≤ 2)
    (ht : ∀ p, a p + a (R p) + a (R (R p)) ≤ 3)
    (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
      (a p : ℝ) * min (w p) (w (R (R p)))) ≤ (k : ℝ) * ∑ p, w p := by
  let f : I × Bool → ℝ := fun p => (a p : ℝ) * min (w p) (w (R (R p)))
  have hloc (p : I × Bool) :
      f p + f (R p) + f (R (R p)) ≤ w p + w (R p) + w (R (R p)) := by
    have h4 : R (R (R (R p))) = R p := by rw [htri]
    simpa only [f, htri, h4] using
      triangle_local_price (hb p) (hb (R p)) (hb (R (R p))) (ht p)
        (hw p) (hw (R p)) (hw (R (R p)))
  have hsum : ∑ p, (f p + f (R p) + f (R (R p))) ≤
      ∑ p, (w p + w (R p) + w (R (R p))) :=
    sum_le_sum fun p _ => hloc p
  have hf1 : ∑ p, f (R p) = ∑ p, f p := Equiv.sum_comp R f
  have hf2 : ∑ p, f (R (R p)) = ∑ p, f p := by
    simpa only [Function.comp_def] using (Equiv.sum_comp R (f ∘ R)).trans hf1
  have hw1 : ∑ p, w (R p) = ∑ p, w p := Equiv.sum_comp R w
  have hw2 : ∑ p, w (R (R p)) = ∑ p, w p := by
    simpa only [Function.comp_def] using (Equiv.sum_comp R (w ∘ R)).trans hw1
  simp only [sum_add_distrib, hf1, hf2, hw1, hw2] at hsum
  have hbase : ∑ p, f p ≤ ∑ p, w p := by linarith
  have hrew :
      (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j), f p) =
        (k : ℝ) * ∑ p, f p := by
    calc
      (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j), f p)
          = ∑ j, ∑ p : I × Bool, if p.1 ∈ D j then f p else 0 := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_filter]
      _ = ∑ p : I × Bool, ∑ j, if p.1 ∈ D j then f p else 0 := sum_comm
      _ = ∑ p : I × Bool, (k : ℝ) * f p := by
            refine sum_congr rfl fun p _ => ?_
            rw [← sum_filter, sum_const, hfreq p.1, nsmul_eq_mul]
      _ = (k : ℝ) * ∑ p, f p := (mul_sum univ f (k : ℝ)).symm
  change (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j), f p) ≤ _
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)

#print axioms triangle_price_sum

end
end CutParityLaw.Triangles
