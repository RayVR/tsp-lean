import Crown

/-!
# Crown metric

The `price` function is a metric on `Cell k` when `2 ≤ k`.
-/

namespace Crown

/-- The `span` value is symmetric. -/
theorem span_symm {k : ℕ} (a b : Cell k) : span a b = span b a := by
  simp only [span, Nat.dist_comm a.1.val b.1.val, eq_comm (a := a.2)]

/-- Two cells with different first indices have a `span` value from `1` to `2 * k - 1`. -/
theorem span_bounds {k : ℕ} {a b : Cell k} (h : a.1 ≠ b.1) :
    1 ≤ span a b ∧ span a b ≤ 2 * k - 1 := by
  have hval : a.1.val ≠ b.1.val := Fin.val_ne_of_ne h
  have ha : a.1.val < 2 * k := a.1.isLt
  have hb : b.1.val < 2 * k := b.1.isLt
  simp only [span, Nat.dist]
  split_ifs <;> omega

/-- The `price` value from a cell to the same cell is zero. -/
theorem price_diag {k : ℕ} (v : Cell k) : price v v = 0 := by
  simp [price]

/-- The `price` value is symmetric. -/
theorem price_symm {k : ℕ} (a b : Cell k) : price a b = price b a := by
  by_cases h1 : a.1 = b.1
  · by_cases h2 : a.2 = b.2
    · simp [price, h1, h2]
    · simp [price, h1, h2, Ne.symm h2]
  · simp [price, h1, Ne.symm h1, span_symm]

/-- Two cells with different first indices have a `price` value of not less than `4 * k - 5`. -/
theorem price_ge_non_diam {k : ℕ} {a b : Cell k} (h : a.1 ≠ b.1) :
    4 * (k : ℝ) - 5 ≤ price a b := by
  have hs : (1 : ℝ) ≤ (span a b : ℝ) := by
    exact_mod_cast (span_bounds h).1
  simp only [price, h, if_false]
  linarith

/-- The maximum `price` value for two cells is `6 * k - 7` when `2 ≤ k`. -/
theorem price_le_max {k : ℕ} (hk : 2 ≤ k) (a b : Cell k) :
    price a b ≤ 6 * (k : ℝ) - 7 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases h1 : a.1 = b.1
  · by_cases h2 : a.2 = b.2
    · simp only [price, h1, h2, if_true]
      linarith
    · simp only [price, h1, h2, if_true, if_false]
      linarith
  · have hs : (span a b : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hnat := (span_bounds h1).2
      have hnat' : span a b + 1 ≤ 2 * k := by omega
      have hcast : (span a b : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hnat'
      linarith
    simp only [price, h1, if_false]
    linarith

/-- Two different cells have a `price` value of more than zero when `2 ≤ k`. -/
theorem price_pos {k : ℕ} (hk : 2 ≤ k) {a b : Cell k} (hab : a ≠ b) :
    0 < price a b := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
    simp only [price, h1, h2, if_true, if_false]
    linarith
  · linarith [price_ge_non_diam h1]

/-- The `price` function obeys the triangle inequality when `2 ≤ k`. -/
theorem price_triangle {k : ℕ} (hk : 2 ≤ k) (a b c : Cell k) :
    price a c ≤ price a b + price b c := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hab : a.1 = b.1
  · by_cases h2 : a.2 = b.2
    · have h : a = b := Prod.ext hab h2
      subst h
      simp [price_diag]
    · by_cases hbc : b.1 = c.1
      · by_cases h3 : b.2 = c.2
        · have h : b = c := Prod.ext hbc h3
          subst h
          simp [price_diag]
        · have hac2 : a.2 = c.2 := by
            cases ha2 : a.2 <;> cases hb2 : b.2 <;> cases hc2 : c.2 <;> simp_all
          have h : a = c := Prod.ext (hab.trans hbc) hac2
          have hab' : price a b = 2 * (k : ℝ) - 2 := by simp [price, hab, h2]
          have hbc' : price b c = 2 * (k : ℝ) - 2 := by simp [price, hbc, h3]
          rw [hab', hbc', h, price_diag]
          linarith
      · have hdiam : price a b = 2 * (k : ℝ) - 2 := by
          simp [price, hab, h2]
        linarith [price_le_max hk a c, price_ge_non_diam hbc]
  · by_cases hbc : b.1 = c.1
    · by_cases h3 : b.2 = c.2
      · have h : b = c := Prod.ext hbc h3
        subst h
        simp [price_diag]
      · have hdiam : price b c = 2 * (k : ℝ) - 2 := by
          simp [price, hbc, h3]
        linarith [price_le_max hk a c, price_ge_non_diam hab]
    · linarith [price_le_max hk a c, price_ge_non_diam hab, price_ge_non_diam hbc]

/-- The `price` function is a metric on `Cell k` when `2 ≤ k`. -/
theorem price_metric {k : ℕ} (hk : 2 ≤ k) :
    (∀ v : Cell k, price v v = 0) ∧
    (∀ a b : Cell k, a ≠ b → 0 < price a b) ∧
    (∀ a b : Cell k, price a b = price b a) ∧
    ∀ a b c : Cell k, price a c ≤ price a b + price b c :=
  ⟨price_diag, fun _ _ h => price_pos hk h, price_symm, price_triangle hk⟩

#print axioms price_metric

end Crown
