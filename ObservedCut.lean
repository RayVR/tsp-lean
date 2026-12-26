import CutTrials

/-!
# Parity after observation of one edge

All rows have the same size. Pairwise negative correlation limits the change
in the mean of an arbitrary cut. The observed edge can be outside the cut.
-/

namespace CutLaw

open Finset

variable {I E : Type} [Fintype I] [DecidableEq E] {p : I → ℝ} {H : I → Finset E}
  {C : Finset E} {e : E}

/-- Number of edges of a row that belong to a specified cut. -/
def crossings (H : I → Finset E) (C : Finset E) (i : I) : ℕ := (C ∩ H i).card

/-- The mass of all rows with a specified edge. -/
def mass (p : I → ℝ) (H : I → Finset E) (e : E) : ℝ :=
  ∑ i, if e ∈ H i then p i else 0

/-- Restrict the row weights to the specified outcome of the observation. -/
def part (p : I → ℝ) (H : I → Finset E) (e : E) (b : Bool) (i : I) : ℝ :=
  if decide (e ∈ H i) = b then p i else 0

theorem crossings_mean (p : I → ℝ) (H : I → Finset E) (C : Finset E) :
    ∑ i, p i * (crossings H C i : ℝ) = ∑ f ∈ C, mass p H f := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show C.filter (fun f => f ∈ H i) = C ∩ H i by ext; simp]
  simp [crossings,mul_comm]

omit [Fintype I] in
theorem part_total (p : I → ℝ) (H : I → Finset E) (e : E) (i : I) :
    part p H e true i + part p H e false i = p i := by
  by_cases h : e ∈ H i <;> simp [part,h]

private theorem part_upper (he : mass p H e = 1/2)
    (hneg : ∀ f, f ≠ e → mass (part p H e true) H f ≤ mass p H f / 2) (A : Finset E) :
    (∑ f ∈ A, mass (part p H e true) H f) ≤ (∑ f ∈ A, mass p H f) / 2 + 1/4 := by
  have h (f : E) : mass (part p H e true) H f ≤
      mass p H f / 2 + if f = e then 1/4 else 0 := by
    by_cases hf : f = e
    · subst f
      have hself : mass (part p H e true) H e = mass p H e := by
        unfold mass
        refine sum_congr rfl fun i _ => ?_
        by_cases h : e ∈ H i <;> simp [h,part]
      rw [hself,he]
      norm_num
    simpa [hf] using hneg f hf
  have hs := sum_le_sum (s := A) fun f _ => h f
  rw [sum_add_distrib,← sum_div,sum_ite_eq'] at hs
  split at hs <;> linarith

variable [Fintype E] {n : ℕ}

private theorem mass_sum (hsize : ∀ i, (H i).card = n) (p : I → ℝ) :
    ∑ f, mass p H f = (∑ i, p i) * n := by
  rw [← crossings_mean]
  simp [crossings,hsize,sum_mul]

/-- In either outcome, the conditional mean of a tight cut lies in [3/2, 5/2]. -/
theorem cut_after_edge (hp : ∑ i, p i = 1) (hsize : ∀ i, (H i).card = n)
    (he : mass p H e = 1/2)
    (hneg : ∀ f, f ≠ e → mass (part p H e true) H f ≤ mass p H f / 2)
    (ht : (∑ f ∈ C, mass p H f) = 2) (b : Bool) :
    (∑ i, part p H e b i) = 1/2 ∧
    3/4 ≤ ∑ i, part p H e b i * (crossings H C i : ℝ) ∧
    (∑ i, part p H e b i * (crossings H C i : ℝ)) ≤ 5/4 := by
  have ht' : (∑ i, part p H e true i) = 1/2 := by simpa [mass,part] using he
  have hsum : (∑ i, part p H e true i) + (∑ i, part p H e false i) = 1 := by
    rw [← sum_add_distrib]
    simp_rw [part_total,hp]
  have h₁ := part_upper he hneg C
  have h₂ := part_upper he hneg Cᶜ
  have h₃ := sum_add_sum_compl C (mass p H)
  have h₄ := sum_add_sum_compl C (mass (part p H e true) H)
  rw [mass_sum hsize,hp] at h₃
  rw [mass_sum hsize,ht'] at h₄
  have hlow : 3/4 ≤ ∑ f ∈ C, mass (part p H e true) H f := by linarith
  have htot : (∑ i, part p H e true i * (crossings H C i : ℝ)) +
      (∑ i, part p H e false i * (crossings H C i : ℝ)) = 2 := by
    rw [← sum_add_distrib]
    simp_rw [← add_mul,part_total,crossings_mean,ht]
  rw [crossings_mean,crossings_mean] at htot
  cases b <;> rw [crossings_mean] <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-- The price of a tight cut can use the result of one edge query.
Only the conditional trial polynomials of this cut enter the parity estimate. -/
theorem one_observation (hp : ∑ i, p i = 1) (hsize : ∀ i, (H i).card = n)
    (he : mass p H e = 1/2)
    (hneg : ∀ f, f ≠ e → mass (part p H e true) H f ≤ mass p H f / 2)
    (ht : (∑ f ∈ C, mass p H f) = 2)
    (hc : ∀ b, Trials (part p H e b) (crossings H C) 3)
    (y : Bool → ℝ) (hy : ∀ b, 0 ≤ y b) :
    (∑ i, if Odd (crossings H C i) then p i * y (decide (e ∈ H i)) else 0) ≤
      35/54 * ∑ i, p i * y (decide (e ∈ H i)) := by
  have h (b : Bool) := cut_after_edge hp hsize he hneg ht b
  have hodd (b : Bool) := (hc b).observed (by rw [(h b).1]; norm_num)
    (by rw [(h b).1]; linarith [(h b).2.1]) (by rw [(h b).1]; linarith [(h b).2.2])
  have hall (i : I) : p i * y (decide (e ∈ H i)) =
      part p H e true i * y true + part p H e false i * y false := by
    by_cases h' : e ∈ H i <;> simp [part,h']
  have hsplit (i : I) : (if Odd (crossings H C i) then p i * y (decide (e ∈ H i)) else 0) =
      (if Odd (crossings H C i) then part p H e true i else 0) * y true +
      (if Odd (crossings H C i) then part p H e false i else 0) * y false := by
    rw [hall]
    split <;> simp
  simp_rw [hsplit,hall,sum_add_distrib,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (hodd true) (hy true),
    mul_le_mul_of_nonneg_right (hodd false) (hy false)]

#print axioms cut_after_edge
#print axioms one_observation
end CutLaw
