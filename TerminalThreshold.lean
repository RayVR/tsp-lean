import NodeBudget

/-!
# A terminal threshold for each denominator

The residue mass, the node charge and the triangle budget give one joint restriction.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [DecidableEq V] in
private theorem residue_mass_le_active {k : ℕ} (hk : 0 < k) (q : V → ℕ) :
    ∑ v, q v % k ≤ (k - 1) * (univ.filter fun v => ¬k ∣ q v).card := by
  calc
    ∑ v, q v % k ≤ ∑ v, if ¬k ∣ q v then k - 1 else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : k ∣ q v
      · simp [hv, Nat.dvd_iff_mod_eq_zero.mp hv]
      · have hlt := Nat.mod_lt (q v) hk
        simp [hv]
        omega
    _ = (k - 1) * (univ.filter fun v => ¬k ∣ q v).card := by
      rw [← sum_filter]
      simp [mul_comm]

/-- The gap excess and the number of terminal sides satisfy a joint lower bound. -/
theorem terminal_gap_threshold (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (g : ℕ) (htwo : 2 * k ≤ L.card + g)
    (hperiod : 5 * k < L.card + ∑ v, q v % k)
    (hbudget : weigh U (triError k q (lengthSum L)) + totalSpare U L + L.card < 3 * g) :
    let t := (terminalSides L).card
    (((k : ℝ) - 2) * L.card + 5 * k <
        ((k : ℝ) - 1) * (3 * g + 2 * ((t : ℝ) - 2))) ∧
      7 * (k : ℝ) <
        (4 * k - 5) * (2 * g - k) + 4 * (k - 1) * ((t : ℝ) - 2) := by
  intro t
  let X := univ.filter fun v => ¬k ∣ q v
  let Z := weigh U (triError k q (lengthSum L)) + totalSpare U L
  have ht : 2 ≤ t := terminalSides_two_le hm hl hL
  have hx : (X.card : ℝ) ≤ Z + 2 * ((t : ℝ) - 2) := by
    simpa only [X, Z] using terminal_charges hu (by omega : 0 < k) q hm hl hL he
  have hresN := residue_mass_le_active (V := V) (by omega : 0 < k) q
  have hres : (((∑ v, q v % k : ℕ) : ℕ) : ℝ) ≤
      (((k - 1) * X.card : ℕ) : ℝ) := by exact_mod_cast hresN
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sum] at hres
  norm_num at hres
  have hp : (((5 * k : ℕ) : ℕ) : ℝ) <
      (((L.card + ∑ v, q v % k : ℕ) : ℕ) : ℝ) := by exact_mod_cast hperiod
  push_cast at hp
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hx' := mul_le_mul_of_nonneg_left hx hk1.le
  have hb' := mul_lt_mul_of_pos_left hbudget hk1
  have hfirst : (((k : ℝ) - 2) * L.card + 5 * k <
      ((k : ℝ) - 1) * (3 * g + 2 * ((t : ℝ) - 2))) := by
    dsimp only [Z] at hx' hb'
    have hchain := lt_of_lt_of_le hp (add_le_add_left (hres.trans hx') (L.card : ℝ))
    nlinarith [hchain, hb']
  refine ⟨hfirst, ?_⟩
  have htwoR : 2 * (k : ℝ) ≤ L.card + g := by exact_mod_cast htwo
  have hkR2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left htwoR hk2
  nlinarith [hfirst, hmul]

#print axioms terminal_gap_threshold

end

end HalfCuts
