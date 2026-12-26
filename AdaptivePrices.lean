import ObservedCut

/-!
# Cut prices that can use information from the sample

At denominator two, only tight cut prices need a restriction. Each can
be a sum of nonnegative prices that each observe a single edge.
-/

namespace CutLaw

open Finset

variable {I E S : Type} [Fintype I] [Fintype E] [DecidableEq E] [Fintype S]
    {p : I → ℝ} {H : I → Finset E} {w : E → ℝ} {D : S → Finset E} {y : S → I → ℝ}

theorem mean_cost (p : I → ℝ) (H : I → Finset E) (w : E → ℝ) :
    (∑ i, p i * ∑ e ∈ H i, w e) = ∑ e, w e * mass p H e := by
  unfold mass
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm (f := fun e i => if e ∈ H i then w e * p i else 0)]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show univ.filter (fun e => e ∈ H i) = H i by ext; simp]
  simp_rw [mul_comm (p i)]

private theorem price_row (hp : ∀ i, 0 ≤ p i)
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e) (i : I) :
    (∑ s, y s i * ∑ e ∈ D s, mass p H e) ≤ ∑ e, w e * mass p H e := by
  have hx (e) : 0 ≤ mass p H e := sum_nonneg fun j _ => by split; exact hp j; exact le_rfl
  calc
    _ = ∑ s, ∑ e, (if e ∈ D s then y s i else 0) * mass p H e := by
      refine sum_congr rfl fun s _ => ?_
      simp [ite_mul,← sum_filter,mul_sum]
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun e _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hpack i e) (hx e)

/-- Sum the estimates for individual cuts and use the edge constraints in each row. -/
theorem dual_budget (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e)
    (bonus : S → ℝ)
    (hc : ∀ s, (∑ i, if Odd (crossings H (D s) i) then p i * y s i else 0) + bonus s ≤
      (∑ i, p i * y s i) * (∑ e ∈ D s, mass p H e) / 3) :
    (∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then y s i else 0)) +
      ∑ s, bonus s ≤ 4/3 * ∑ e, w e * mass p H e := by
  let W := ∑ e, w e * mass p H e
  have hrow : ∑ s, (∑ i, p i * y s i) * (∑ e ∈ D s, mass p H e) ≤ W := by
    calc
      _ = ∑ i, p i * (∑ s, y s i * ∑ e ∈ D s, mass p H e) := by
        simp only [sum_mul,mul_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i, p i * W :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (price_row hp hpack i) (hp i)
      _ = W := by rw [← sum_mul,h1,one_mul]
  have hodd := sum_le_sum (s := univ) fun s _ => hc s
  rw [sum_add_distrib,← sum_div,sum_comm] at hodd
  simp only [mul_add,sum_add_distrib]
  rw [mean_cost]
  conv_lhs => simp only [mul_sum,mul_ite,mul_zero]
  unfold W at hrow
  linarith only [hrow,hodd]

/-- A fixed cut packing obeys the four-thirds bound at any denominator.
The factorization concerns one cut at a time. -/
theorem fixed_prices (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hmin : ∀ s, 2 ≤ ∑ e ∈ D s, mass p H e)
    (hc : ∀ s, ∃ n, Trials p (crossings H (D s)) n)
    (a : S → ℝ) (ha : ∀ s, 0 ≤ a s)
    (hpack : ∀ e, (∑ s, if e ∈ D s then a s else 0) ≤ w e) :
    ∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then a s else 0) ≤
      4/3 * ∑ e, w e * mass p H e := by
  suffices hh : (∑ i, p i * ((∑ e ∈ H i, w e) +
      ∑ s, if Odd (crossings H (D s) i) then a s else 0)) + (∑ _ : S, (0:ℝ)) ≤
        4/3 * ∑ e, w e * mass p H e from by simpa using hh
  refine dual_budget (H := H) (D := D) (y := fun s _ => a s) hp h1
    (fun _ => hpack) (fun _ => 0) ?_
  intro s
  obtain ⟨n,h⟩ := hc s
  have ho := h.fixed h1 (by rw [crossings_mean]; exact hmin s)
  rw [crossings_mean] at ho
  have hf (i) : (if Odd (crossings H (D s) i) then p i * a s else 0) =
      (if Odd (crossings H (D s) i) then p i else 0) * a s := by simp [ite_mul]
  simp_rw [hf,← sum_mul,h1]
  linarith [mul_le_mul_of_nonneg_right ho (ha s)]

variable {n : ℕ}

private theorem tight_price {C : Finset E} {a : I → ℝ}
    (h1 : ∑ i, p i = 1) (hsize : ∀ i, (H i).card = n)
    (hx : ∀ e, mass p H e = 1/2)
    (hneg : ∀ e f, f ≠ e → mass (part p H e true) H f ≤ 1/4)
    (ht : (∑ e ∈ C, mass p H e) = 2)
    (htrial : ∀ e b, Trials (part p H e b) (crossings H C) 3)
    (ha : ∃ g : E → Bool → ℝ, (∀ e b, 0 ≤ g e b) ∧
        ∀ i, a i = ∑ e, g e (decide (e ∈ H i))) :
    (∑ i, if Odd (crossings H C i) then p i * a i else 0) ≤
      35/54 * (∑ i, p i * a i) := by
  obtain ⟨g,hg,ha⟩ := ha
  have he (e) := one_observation h1 hsize (hx e)
    (fun f hf => by rw [hx]; linarith [hneg e f hf]) ht (htrial e) (g e) (hg e)
  have hs := sum_le_sum (s := univ) fun e _ => he e
  rw [sum_comm,← mul_sum] at hs
  conv_rhs at hs => arg 2; rw [sum_comm]
  have hsplit (i : I) :
      (if Odd (crossings H C i) then p i * a i else 0) =
      ∑ e, if Odd (crossings H C i) then p i * g e (decide (e ∈ H i)) else 0 := by
    by_cases h : Odd (crossings H C i) <;> simp [h,ha i,mul_sum]
  simp_rw [hsplit,ha]
  exact hs.trans_eq (by congr 1; simp only [mul_sum])

/-- At denominator two the cut estimates are automatic above size four. -/
theorem half_prices (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2)
    (hmin : ∀ s, (D s).card = 4 ∨ 6 ≤ (D s).card)
    (hy : ∀ s i, 0 ≤ y s i)
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e)
    (bonus : S → ℝ)
    (hc : ∀ s, (D s).card = 4 →
      (∑ i, if Odd (crossings H (D s) i) then p i * y s i else 0) + bonus s ≤
        2/3 * ∑ i, p i * y s i) :
    (∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then y s i else 0)) +
      (∑ s, if (D s).card = 4 then bonus s else 0) ≤ 2/3 * ∑ e, w e := by
  have htotal : 4/3 * (∑ e, w e * mass p H e) = 2/3 * ∑ e, w e := by
    simp_rw [hx,← sum_mul]
    ring
  rw [← htotal]
  refine dual_budget hp h1 hpack _ (fun s => ?_)
  have hmean : (∑ e ∈ D s, mass p H e) = (D s).card / (2 : ℝ) := by
    simp [hx]
    ring
  rcases hmin s with ht|hl
  · rw [hmean,if_pos ht,ht]
    push_cast
    linarith only [hc s ht]
  rw [hmean,if_neg (show (D s).card ≠ 4 by omega),add_zero]
  have hm : (6 : ℝ) ≤ (D s).card := by exact_mod_cast hl
  have hle : 0 ≤ ∑ i, p i * y s i := sum_nonneg fun i _ => mul_nonneg (hp i) (hy s i)
  refine (sum_le_sum (g := fun i => p i * y s i) fun i _ => ?_).trans ?_
  · split
    · exact le_rfl
    exact mul_nonneg (hp i) (hy s i)
  nlinarith only [mul_le_mul_of_nonneg_left hm hle]

/-- Only tight cuts need a price restriction. On each four-edge cut, the price
can be a sum of nonnegative functions of individual edge indicators. The
functions can differ between cuts. Other cut prices can use the entire row. -/
theorem observed_prices (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hsize : ∀ i, (H i).card = n) (hx : ∀ e, mass p H e = 1/2)
    (hneg : ∀ e f, f ≠ e → mass (part p H e true) H f ≤ 1/4)
    (hmin : ∀ s, (D s).card = 4 ∨ 6 ≤ (D s).card)
    (htrial : ∀ s, (D s).card = 4 → ∀ e b, Trials (part p H e b) (crossings H (D s)) 3)
    (hy : ∀ s i, 0 ≤ y s i)
    (hread : ∀ s, (D s).card = 4 → ∃ g : E → Bool → ℝ, (∀ e b, 0 ≤ g e b) ∧
        ∀ i, y s i = ∑ e, g e (decide (e ∈ H i)))
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e) :
    (∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then y s i else 0)) +
      (∑ s, if (D s).card = 4 then (∑ i, p i * y s i) / 54 else 0) ≤
        2/3 * ∑ e, w e := by
  refine half_prices hp h1 hx hmin hy hpack (fun s => (∑ i, p i * y s i) / 54) ?_
  intro s ht
  have he : (∑ e ∈ D s, mass p H e) = 2 := by norm_num [hx,ht]
  linarith only [tight_price h1 hsize hx hneg he (htrial s ht) (hread s ht)]

#print axioms observed_prices

#print axioms fixed_prices
end CutLaw
