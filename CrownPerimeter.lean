import CrownRest

/-!
# The residual perimeter of a crown

For three different cells on three diameters, the residual must
supply one unit. For three different cells on two diameters, the
two edges to the third cell have a fixed sum.
-/

namespace Crown
variable {k : ℕ}

/-- The sum of the two signed terms is at most the residual perimeter. -/
theorem perimeter (v a b : Cell k) :
    (2*(k : ℝ)-3) * (if v.1 ≠ a.1 ∧ v.1 ≠ b.1 ∧ a.1 ≠ b.1 then -1 else 0) -
    (2*(k : ℝ)-2) * (if v ≠ a ∧ v ≠ b ∧ a ≠ b then -1 else 0) ≤
    rest v a + rest v b + rest a b := by
  have h0 := add_nonneg (add_nonneg (rest_nonneg v a) (rest_nonneg v b)) (rest_nonneg a b)
  by_cases hd : v.1 ≠ a.1 ∧ v.1 ≠ b.1 ∧ a.1 ≠ b.1
  · have ht : v ≠ a ∧ v ≠ b ∧ a ≠ b :=
      ⟨fun h => hd.1 (congrArg Prod.fst h),fun h => hd.2.1 (congrArg Prod.fst h),
        fun h => hd.2.2 (congrArg Prod.fst h)⟩
    rw [if_pos hd,if_pos ht]
    linarith [rest_three v a b hd.1 hd.2.1 hd.2.2]
  rw [if_neg hd]
  by_cases ht : v ≠ a ∧ v ≠ b ∧ a ≠ b
  · rw [if_pos ht]
    have hdiff {x y : Cell k} (h : x ≠ y) (he : x.1 = y.1) : x.2 ≠ y.2 :=
      fun hh => h (Prod.ext he hh)
    have hp : ¬ (v.1 = a.1 ∧ v.1 = b.1) := by
      rintro ⟨ha,hb⟩
      have h1 := hdiff ht.1 ha
      have h2 := hdiff ht.2.1 hb
      have h3 := hdiff ht.2.2 (ha.symm.trans hb)
      cases hv : v.2 <;> cases ha : a.2 <;> cases hb : b.2 <;> simp_all
    by_cases hva : v.1 = a.1
    · have h := rest_opposite v a b hva (hdiff ht.1 hva) (fun hb => hp ⟨hva,hb⟩)
      linarith [rest_nonneg v a]
    by_cases hvb : v.1 = b.1
    · have h := rest_opposite v b a hvb (hdiff ht.2.1 hvb) hva
      rw [rest_symm b a] at h
      linarith [rest_nonneg v b]
    have hab : a.1 = b.1 := by by_contra hh; exact hd ⟨hva,hvb,hh⟩
    have h := rest_opposite a b v hab (hdiff ht.2.2 hab) (Ne.symm hva)
    rw [rest_symm a v,rest_symm b v] at h
    linarith [rest_nonneg a b]
  rw [if_neg ht]
  simpa using h0

#print axioms perimeter
end Crown
