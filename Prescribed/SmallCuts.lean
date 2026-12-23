import PairFrequencies

/-!
# Prescribed edge counts with two-edge cuts

A second copy corrects each two-edge cut that has the wrong preferred parity.
-/

namespace RailBridge.Paired
open Finset
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem boundary_cast_two (A : Finset E) (f : V → Bool) :
    ((boundary (fun e : A => g e.val) f : ℕ) : ZMod 2) =
      ∑ e ∈ A, ((f (g e).1).toNat + (f (g e).2).toNat : ZMod 2) := by
  rw [boundary]
  push_cast
  calc
    (∑ e : A, ((jump (f (g e.val).1) (f (g e.val).2) : ℕ) : ZMod 2)) =
        ∑ e ∈ A, ((jump (f (g e).1) (f (g e).2) : ℕ) : ZMod 2) :=
      by simpa using (sum_coe_sort A
        (fun e => ((jump (f (g e).1) (f (g e).2) : ℕ) : ZMod 2)))
    _ = _ := by
      refine sum_congr rfl fun e he => ?_
      by_cases h₁ : f (g e).1 = false <;> by_cases h₂ : f (g e).2 = false <;>
        simp [h₁, h₂, jump, show (1 : ZMod 2) + 1 = 0 by decide]

#print axioms boundary_cast_two

private theorem signed_edge_set_small (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hs : Even S.card) (b : E → ℕ)
    (hb : ∀ e, b e = 1 ∨ b e = 2)
    (hne : ∀ f : V → Bool, boundary g f ≠ 1)
    (hc : ∀ f : V → Bool, boundary g f ≤ 2 →
      (∑ e ∈ univ.filter (fun e => b e = 2),
        ((f (g e).1).toNat + (f (g e).2).toNat : ZMod 2)) =
          ∑ v ∈ S, ((f v).toNat : ZMod 2))
    (w : E → ℝ) :
    ∃ D : Finset E, (∀ f : V → ZMod 2,
      (∑ e ∈ D, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      3 * (∑ e ∈ D, w e) ≤ ∑ e, (b e : ℝ) * w e := by
  let F := univ.filter fun e => w e < 0
  let P := univ.filter fun e => b e = 2
  let R := F ∆ P
  let copy : E ⊕ R → E := Sum.elim id fun e => e.val
  let g' : E ⊕ R → V × V := fun e => g (copy e)
  obtain ⟨T, ht, hF, _⟩ := FractionalCuts.odd_endpoint_set (fun e : F => g e.val)
  have hF' (f : V → ZMod 2) :
      (∑ e ∈ F, (f (g e).1 + f (g e).2)) = ∑ v ∈ T, f v := by
    rw [← hF f]
    exact (sum_coe_sort F fun e => f (g e).1 + f (g e).2).symm
  have hTS : Even (T ∆ S).card := by
    have h := sum_symmDiff T S fun _ => (1 : ZMod 2)
    simpa only [sum_const, nsmul_eq_mul, mul_one, ZMod.eq_zero_iff_even.mpr ht,
      ZMod.eq_zero_iff_even.mpr hs, add_zero, ZMod.eq_zero_iff_even] using h
  have cuts (U : Finset V) (hu : Odd (U ∩ (T ∆ S)).card) :
      3 ≤ boundary g' (fun v => decide (v ∈ U)) := by
    let f : V → Bool := fun v => decide (v ∈ U)
    let z : V → ZMod 2 := fun v => ((f v).toNat : ZMod 2)
    have hsum : boundary g' f = boundary g f + boundary (fun e : R => g e.val) f := by
      simp [g', copy, boundary, Fintype.sum_sum_type]
    change 3 ≤ boundary g' f
    rw [hsum]
    by_cases hlarge : 3 ≤ boundary g f
    · omega
    have hsmall : boundary g f ≤ 2 := by omega
    have hRsum : (∑ e ∈ R, (z (g e).1 + z (g e).2)) = 1 := by
      rw [show R = F ∆ P by rfl, sum_symmDiff, hF' z]
      rw [show P = univ.filter (fun e => b e = 2) by rfl, hc f hsmall]
      rw [← sum_symmDiff]
      have hcard : (∑ v ∈ T ∆ S, z v) = (((U ∩ (T ∆ S)).card : ℕ) : ZMod 2) := by
        have hnat : (∑ v ∈ T ∆ S, (f v).toNat) = (U ∩ (T ∆ S)).card := by
          calc
            (∑ v ∈ T ∆ S, (f v).toNat) =
                ∑ v ∈ T ∆ S, if v ∈ U then 1 else 0 := by
              refine sum_congr rfl fun v hv => ?_
              by_cases hU : v ∈ U <;> simp [f, hU]
            _ = ((T ∆ S).filter fun v => v ∈ U).card :=
              sum_boole (fun v => v ∈ U) (T ∆ S)
            _ = (U ∩ (T ∆ S)).card := by congr 1; ext; simp [and_comm]
        calc
          (∑ v ∈ T ∆ S, z v) = (((∑ v ∈ T ∆ S, (f v).toNat) : ℕ) : ZMod 2) := by
            simp only [z]
            push_cast
            rfl
          _ = _ := congrArg (fun n : ℕ => (n : ZMod 2)) hnat
      rw [hcard]
      exact ZMod.eq_one_iff_odd.mpr hu
    have hcopy : ((boundary (fun e : R => g e.val) f : ℕ) : ZMod 2) = 1 := by
      rw [boundary_cast_two R f]
      exact hRsum
    have hcopypos : 0 < boundary (fun e : R => g e.val) f := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero] at hcopy
      exact one_ne_zero hcopy.symm
    have hcopyle : boundary (fun e : R => g e.val) f ≤ boundary g f := by
      rw [boundary, boundary]
      calc
        (∑ e : R, jump (f (g e.val).1) (f (g e.val).2)) =
            ∑ e ∈ R, jump (f (g e).1) (f (g e).2) := by
          simpa using (sum_coe_sort R fun e => jump (f (g e).1) (f (g e).2))
        _ ≤ ∑ e ∈ univ, jump (f (g e).1) (f (g e).2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ R) fun e heR he => Nat.zero_le _
        _ = ∑ e, jump (f (g e).1) (f (g e).2) := by rfl
    have hbasepos : 0 < boundary g f := hcopypos.trans_le hcopyle
    have hbase : boundary g f = 2 := by
      have hne1 := hne f
      omega
    omega
  have hloop : ∀ e, (g' e).1 ≠ (g' e).2 := by
    rintro (e | e)
    · exact hl e
    · exact hl e.val
  let a : E ⊕ R → ℝ := fun e => |w (copy e)|
  obtain ⟨J, hJ, hcost⟩ := third_edge_set hloop (T ∆ S) cuts a fun e => abs_nonneg _
  obtain ⟨C, hCcost, hC⟩ := keep_odd (fun e : J => copy e.val) (fun e => |w e|)
    (fun e => abs_nonneg _)
  have hCpar (f : V → ZMod 2) :
      (∑ e ∈ C, (f (g e).1 + f (g e).2)) = ∑ v ∈ T ∆ S, f v := by
    rw [hC (fun e => f (g e).1 + f (g e).2)]
    calc
      (∑ e : J, (f (g (copy e.val)).1 + f (g (copy e.val)).2)) =
          ∑ e ∈ J, (f (g (copy e)).1 + f (g (copy e)).2) := by
        simpa using (sum_coe_sort J fun e => f (g (copy e)).1 + f (g (copy e)).2)
      _ = _ := by simpa only [g'] using hJ f
  have hbudget :
      3 * (∑ e ∈ C, |w e|) ≤ (∑ e, |w e|) + ∑ e ∈ R, |w e| := by
    calc
      3 * (∑ e ∈ C, |w e|) ≤ 3 * ∑ e : J, |w (copy e.val)| :=
        mul_le_mul_of_nonneg_left hCcost (by norm_num)
      _ = 3 * ∑ e ∈ J, a e := by
        congr 1
        simpa only [a] using (sum_coe_sort J fun e => |w (copy e)|)
      _ ≤ ∑ e, a e := hcost
      _ = (∑ e, |w e|) + ∑ e ∈ R, |w e| := by
        rw [Fintype.sum_sum_type]
        congr 1
        simpa [a, copy] using (sum_coe_sort R fun e => |w e|)
  refine ⟨F ∆ C, fun f => ?_, ?_⟩
  · rw [sum_symmDiff, hCpar f, sum_symmDiff, ← hF' f, ← add_assoc]
    rw [show ∀ x : ZMod 2, x + x = 0 by decide, zero_add]
  · have hD : (∑ e ∈ F ∆ C, w e) = ∑ e, if e ∈ F ∆ C then w e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hD, mul_sum]
    have hCsum : 3 * (∑ e ∈ C, |w e|) = ∑ e, if e ∈ C then 3 * |w e| else 0 := by
      rw [mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
    have hRsum : (∑ e, |w e|) + ∑ e ∈ R, |w e| =
        ∑ e, (|w e| + if e ∈ R then |w e| else 0) := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hCsum, hRsum] at hbudget
    suffices hpoint :
        (∑ e, ((3 * (if e ∈ F ∆ C then w e else 0)) +
            (|w e| + if e ∈ R then |w e| else 0))) ≤
          ∑ e, ((b e : ℝ) * w e + if e ∈ C then 3 * |w e| else 0) by
      simp only [sum_add_distrib] at hpoint hbudget
      linarith
    refine sum_le_sum fun e he => ?_
    by_cases hn : w e < 0
    · have heF : e ∈ F := mem_filter.mpr ⟨mem_univ _, hn⟩
      rcases hb e with hb₁ | hb₂ <;> by_cases heC : e ∈ C
      · have heP : e ∉ P := by simp [P, hb₁]
        simp [mem_symmDiff, heF, heP, heC, R, hb₁, abs_of_neg hn]
        linarith
      · have heP : e ∉ P := by simp [P, hb₁]
        simp [mem_symmDiff, heF, heP, heC, R, hb₁, abs_of_neg hn]
        linarith
      · have heP : e ∈ P := by simp [P, hb₂]
        simp [mem_symmDiff, heF, heP, heC, R, hb₂, abs_of_neg hn]
        linarith
      · have heP : e ∈ P := by simp [P, hb₂]
        simp [mem_symmDiff, heF, heP, heC, R, hb₂, abs_of_neg hn]
        linarith
    · have heF : e ∉ F := by simp [F, hn]
      have hw0 : 0 ≤ w e := le_of_not_gt hn
      rcases hb e with hb₁ | hb₂ <;> by_cases heC : e ∈ C
      · have heP : e ∉ P := by simp [P, hb₁]
        simp [mem_symmDiff, heF, heP, heC, R, hb₁, abs_of_nonneg hw0]
        linarith
      · have heP : e ∉ P := by simp [P, hb₁]
        simp [mem_symmDiff, heF, heP, heC, R, hb₁, abs_of_nonneg hw0]
      · have heP : e ∈ P := by simp [P, hb₂]
        simp [mem_symmDiff, heF, heP, heC, R, hb₂, abs_of_nonneg hw0]
        linarith
      · have heP : e ∈ P := by simp [P, hb₂]
        simp [mem_symmDiff, heF, heP, heC, R, hb₂, abs_of_nonneg hw0]
        linarith

/-- Prescribe one or two copies of each edge when two-edge cuts have the required parity. -/
theorem parity_counts_small (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hs : Even S.card) (b : E → ℕ)
    (hb : ∀ e, b e = 1 ∨ b e = 2)
    (hne : ∀ f : V → Bool, boundary g f ≠ 1)
    (hc : ∀ f : V → Bool, boundary g f ≤ 2 →
      (∑ e ∈ univ.filter (fun e => b e = 2),
        ((f (g e).1).toNat + (f (g e).2).toNat : ZMod 2)) =
          ∑ v ∈ S, ((f v).toNat : ZMod 2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (3 * q) → Finset E,
      (∀ i, ∀ f : V → ZMod 2,
        (∑ e ∈ D i, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      ∀ e, (∑ i, if e ∈ D i then 1 else 0) = q * b e := by
  let J := {D : Finset E // ∀ f : V → ZMod 2,
    (∑ e ∈ D, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v}
  let L (j : J) (e : E) : ℕ := if e ∈ j.val then 1 else 0
  have h (w : E → ℝ) :
      ∃ j : J, (∑ e, (L j e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / (3 : ℕ) * w e := by
    obtain ⟨D, hD, hp⟩ := signed_edge_set_small hl S hs b hb hne hc w
    refine ⟨⟨D, hD⟩, ?_⟩
    simp only [L, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter, Nat.cast_ofNat]
    calc
      ∑ e ∈ D, w e ≤ (∑ e, (b e : ℝ) * w e) / 3 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by simpa [mul_comm] using hp)
      _ = ∑ e, (b e : ℝ) / 3 * w e := by
        rw [sum_div]
        refine sum_congr rfl fun e _ => ?_
        ring
  obtain ⟨q, hq, d, hd⟩ := signed_load 3 (by decide) L b h
  exact ⟨q, hq, fun i => (d i).val, fun i => (d i).property, hd⟩

#print axioms parity_counts_small

end
end RailBridge.Paired
