import CornerAverages
import SplitDegrees

/-!
# Root and child laws from a common coin

Change all four bits of an even parity vector with one independent fair coin.
The first two bits differ with probability two thirds.
The first bit differs from each other bit with probability at most two thirds.
The output gives a complementary distribution in the triangular region.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The pattern code for an even four-bit vector. -/
private def encode (v : Fin 4 → Bool) : Pattern :=
  if v 0 = v 1 then
    if v 0 = v 2 then (3, v 0) else (2, !v 0)
  else
    if v 0 = v 2 then (1, !v 0) else (0, !v 0)

private theorem encode_parity_four (b0 b1 b2 b3 : Bool)
    (he : (b0.toNat + b1.toNat + b2.toNat + b3.toNat) % 2 = 0) :
    ∀ j : Fin 4, parity (encode ![b0, b1, b2, b3]) j = ![b0, b1, b2, b3] j := by
  revert b0 b1 b2 b3 he
  decide

private theorem encode_parity (v : Fin 4 → Bool)
    (he : Even (∑ j, (v j).toNat)) :
    ∀ j : Fin 4, parity (encode v) j = v j := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    funext j
    fin_cases j <;> rfl
  rw [Fin.sum_univ_four, Nat.even_iff] at he
  rw [hv]
  exact encode_parity_four (v 0) (v 1) (v 2) (v 3) he

theorem raw_pair_le {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hs : ∑ a, μ a = 1)
    (p : Ω → Fin 4 → Bool)
    (hbit : ∀ j, (∑ a, if p a j then μ a else 0) = 0 ∨
      (∑ a, if p a j then μ a else 0) = 2 / 3)
    (i j : Fin 4) :
    difference μ (fun a => p a i) (fun a => p a j) ≤ 2 / 3 := by
  have hsum : difference μ (fun a => p a i) (fun a => p a j) ≤
      (∑ a, if p a i then μ a else 0) + (∑ a, if p a j then μ a else 0) := by
    unfold difference
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    cases hi : p a i <;> cases hj : p a j <;> simp [hi, hj]
    linarith [hμ a]
  rcases hbit i with hi | hi <;> rcases hbit j with hj | hj
  · linarith
  · linarith
  · linarith
  · have htri := difference_sum_le μ hμ hs
      (fun a => p a i) (fun a => p a j) (fun _ => false)
    have hdi : difference μ (fun a => p a i) (fun _ => false) =
        ∑ a, if p a i then μ a else 0 := by
      simp [difference]
    have hdj : difference μ (fun a => p a j) (fun _ => false) =
        ∑ a, if p a j then μ a else 0 := by
      simp [difference]
    linarith

/-- A fair coin flip on an even parity vector gives a distribution in the triangular region. -/
theorem half_pattern {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hs : ∑ a, μ a = 1)
    (p : Ω → Fin 4 → Bool) (he : ∀ a, Even (∑ j, (p a j).toNat))
    (hd : (∑ a, if p a 0 ≠ p a 1 then μ a else 0) = 2 / 3)
    (h2 : (∑ a, if p a 0 ≠ p a 2 then μ a else 0) ≤ 2 / 3)
    (h3 : (∑ a, if p a 0 ≠ p a 3 then μ a else 0) ≤ 2 / 3) :
    ∃ (t : Ω × Bool → Pattern) (w : Fin 4 → Bool → ℝ),
      (∀ a j, parity (t a) j = (p a.1 j ^^ a.2)) ∧
      Projects (fun a : Ω × Bool => μ a.1 / 2) t w ∧
      Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3 ∧
      ∀ i j, xorMass w i j = difference μ (fun x => p x i) (fun x => p x j) := by
  let t : Ω × Bool → Pattern := fun a =>
    ((encode (p a.1)).1, (encode (p a.1)).2 ^^ a.2)
  let w : Fin 4 → Bool → ℝ := fun s _ =>
    ∑ x : Ω, if (encode (p x)).1 = s then μ x / 2 else 0
  have hpar : ∀ a j, parity (t a) j = (p a.1 j ^^ a.2) := by
    intro ⟨x, c⟩ j
    dsimp only [t, parity, stateBit]
    rw [← Bool.xor_assoc]
    exact congrArg (fun b : Bool => xor b c) (encode_parity (p x) (he x) j)
  have hproj : Projects (fun a : Ω × Bool => μ a.1 / 2) t w := by
    intro s b
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hsx : (encode (p x)).1 = s
    · cases hc : (encode (p x)).2 <;> cases b <;>
        simp [t, hsx, hc, Fintype.sum_bool]
    · simp [t, hsx, Fintype.sum_bool]
  have hcomp : Complementary w := fun _ => rfl
  have hnn : ∀ s b, 0 ≤ w s b := fun s _ =>
    sum_nonneg fun x _ => by
      split_ifs
      · linarith [hμ x]
      · exact le_rfl
  have htot : ∑ s, stateMass w s = 1 := by
    have hm := hproj.mean_eq (fun _ => 1)
    simp only [mean, mul_one, Fintype.sum_prod_type, Fintype.sum_bool] at hm
    have hhalf : ∑ x : Ω, (μ x / 2 + μ x / 2) = 1 := by
      simpa [add_halves] using hs
    simpa [stateMass, Fintype.sum_bool] using hm.trans hhalf
  have hxor (i j : Fin 4) :
      xorMass w i j = difference μ (fun x => p x i) (fun x => p x j) := by
    rw [← hproj.difference_eq i j]
    unfold difference
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [hpar, Fintype.sum_bool]
    have hne (c : Bool) : ((p x i ^^ c) ≠ (p x j ^^ c)) ↔ p x i ≠ p x j := by
      cases p x i <;> cases p x j <;> cases c <;> decide
    by_cases h : p x i = p x j <;> simp [hne, h, add_halves]
  have h01 : xorMass w 0 1 = 2 / 3 := by
    rw [hxor 0 1]
    exact hd
  have h02 : xorMass w 0 2 ≤ 2 / 3 := by
    rw [hxor 0 2]
    exact h2
  have h03 : xorMass w 0 3 ≤ 2 / 3 := by
    rw [hxor 0 3]
    exact h3
  have hfeas : FeasibleRegion w := by
    refine ⟨⟨hnn, htot⟩, ?_, ?_⟩
    · rwa [← xorMass_zero_one]
    · rw [xorMass_zero_two] at h02
      have hsum4 : stateMass w 0 + stateMass w 1 + stateMass w 2 + stateMass w 3 = 1 := by
        simpa [Fin.sum_univ_four] using htot
      linarith
  exact ⟨t, w, hpar, hproj, hcomp, hfeas, h03, hxor⟩

/-- Make a pattern map for `corner k` from the input bits and a fair coin. -/
theorem anchored_pattern {Ω : Type} [Fintype Ω] (k : Fin 3) (μ : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hs : ∑ a, μ a = 1) (p : Ω → Fin 4 → Bool)
    (he : ∀ a, Even (∑ j, (p a j).toNat))
    (hzero : ∀ a j, j ∉ activeRoot k → p a j = false)
    (hbit : ∀ j ∈ activeRoot k, (∑ a, if p a j then μ a else 0) = 2/3) :
    ∃ (r : Ω × Bool → Pattern),
      (∀ a j, parity (r a) j = (p a.1 j ^^ a.2)) ∧
      Projects (fun a : Ω × Bool => μ a.1 / 2) r (corner k) := by
  have h0 (a : Ω) : p a 0 = false := hzero a 0 (by fin_cases k <;> decide)
  have hb (j : Fin 4) :
      (∑ a, if p a j then μ a else 0) = if j ∈ activeRoot k then 2/3 else 0 := by
    split_ifs with hj
    · exact hbit j hj
    · simp [hzero _ j hj]
  have hle (j : Fin 4) : (∑ a, if p a 0 ≠ p a j then μ a else 0) ≤ 2 / 3 := by
    have hh : (∑ a, if p a j then μ a else 0) ≤ 2 / 3 := by
      rw [hb]
      split <;> norm_num
    simpa [h0] using hh
  obtain ⟨r, w, hr, hp, hc, hf, _, hx⟩ := half_pattern μ hμ hs p he
    (by simpa [h0] using hbit 1 (by fin_cases k <;> decide)) (hle 2) (hle 3)
  refine ⟨r, hr, ?_⟩
  have hm (j : Fin 4) : xorMass w 0 j = if j ∈ activeRoot k then 2/3 else 0 := by
    rw [hx]
    simpa [difference, h0] using hb j
  have h2 := hm 2
  have h3 := hm 3
  rw [xorMass_zero_two] at h2
  rw [xorMass_zero_three] at h3
  have h1 := hf.2.1
  have ht : stateMass w 0 + stateMass w 1 + stateMass w 2 + stateMass w 3 = 1 := by
    simpa [Fin.sum_univ_four] using hf.1.2
  intro s b
  rw [hp s b]
  have hs' : stateMass w s = 2 * w s b := by
    cases b <;> simp [stateMass, Fintype.sum_bool, hc s] <;> ring
  fin_cases k <;> fin_cases s <;> simp [activeRoot, corner] at h2 h3 hs' ⊢ <;> linarith

#print axioms raw_pair_le
#print axioms half_pattern
#print axioms anchored_pattern

end
end CutParityLaw
