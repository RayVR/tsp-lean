import CrownMetric

/-!
# Lemmas for the rest function

This file gives four lemmas for `Crown.rest`.
The lemmas give symmetry, a minimum value of zero, and two sums.
The first sum is for opposite cells.
The second sum is for three different cells.
-/

namespace Crown

variable {k : ℕ}

private lemma span_opposite {a b c : Cell k} (hab : a.1 = b.1) (hopp : a.2 ≠ b.2) :
    span a c + span b c = 2 * k := by
  have hval : a.1.val = b.1.val := congrArg Fin.val hab
  have ha := a.1.isLt
  have hc := c.1.isLt
  unfold span Nat.dist
  cases ha2 : a.2 <;> cases hb2 : b.2 <;> cases hc2 : c.2 <;> simp_all <;> omega

private lemma dist_three_same {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    4 ≤ Nat.dist x y + Nat.dist x z + Nat.dist y z := by
  unfold Nat.dist
  omega

private lemma dist_three_mixed {x y z : ℕ}
    (hx : x < 2 * k) (hy : y < 2 * k) (hz : z < 2 * k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    4 ≤ Nat.dist x y + (2 * k - Nat.dist x z) + (2 * k - Nat.dist y z) := by
  unfold Nat.dist
  omega

private lemma span_three {v a b : Cell k}
    (hva : v.1 ≠ a.1) (hvb : v.1 ≠ b.1) (hab : a.1 ≠ b.1) :
    4 ≤ span v a + span v b + span a b := by
  rcases v with ⟨v1, v2⟩
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  have hv := v1.isLt
  have ha := a1.isLt
  have hb := b1.isLt
  have h1 : v1.val ≠ a1.val := fun h => hva (Fin.ext h)
  have h2 : v1.val ≠ b1.val := fun h => hvb (Fin.ext h)
  have h3 : a1.val ≠ b1.val := fun h => hab (Fin.ext h)
  cases v2 <;> cases a2 <;> cases b2 <;> simp only [span, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false]
  · exact dist_three_same h1 h2 h3
  · exact dist_three_mixed hv ha hb h1 h2 h3
  · have h := dist_three_mixed hv hb ha h2 h1 h3.symm
    rw [Nat.dist_comm b1.val a1.val] at h
    omega
  · have h := dist_three_mixed ha hb hv h3 h1.symm h2.symm
    rw [Nat.dist_comm a1.val v1.val, Nat.dist_comm b1.val v1.val] at h
    omega
  · have h := dist_three_mixed ha hb hv h3 h1.symm h2.symm
    rw [Nat.dist_comm a1.val v1.val, Nat.dist_comm b1.val v1.val] at h
    omega
  · have h := dist_three_mixed hv hb ha h2 h1 h3.symm
    rw [Nat.dist_comm b1.val a1.val] at h
    omega
  · exact dist_three_mixed hv ha hb h1 h2 h3
  · exact dist_three_same h1 h2 h3

theorem rest_symm (a b : Cell k) : rest a b = rest b a := by
  unfold rest
  by_cases h : a.1 = b.1
  · simp [h]
  · simp [h, Ne.symm h, span_symm]

theorem rest_nonneg (a b : Cell k) : 0 ≤ rest a b := by
  unfold rest
  split_ifs with h
  · exact le_rfl
  · exact sub_nonneg.mpr (by exact_mod_cast (span_bounds h).1)

theorem rest_opposite (a b c : Cell k) (hab : a.1 = b.1) (hopp : a.2 ≠ b.2) (hac : a.1 ≠ c.1) :
    rest a c + rest b c = 2*(k : ℝ)-2 := by
  have hbc : b.1 ≠ c.1 := hab ▸ hac
  simp only [rest, hac, hbc, ↓reduceIte]
  have hsum : (span a c : ℝ) + (span b c : ℝ) = 2 * (k : ℝ) := by
    exact_mod_cast span_opposite hab hopp
  linarith

theorem rest_three (v a b : Cell k)
    (hva : v.1 ≠ a.1) (hvb : v.1 ≠ b.1) (hab : a.1 ≠ b.1) :
    1 ≤ rest v a + rest v b + rest a b := by
  simp only [rest, hva, hvb, hab, ↓reduceIte]
  have hsum : (4 : ℝ) ≤ (span v a : ℝ) + (span v b : ℝ) + (span a b : ℝ) := by
    exact_mod_cast span_three hva hvb hab
  linarith

#print axioms rest_symm
#print axioms rest_nonneg
#print axioms rest_opposite
#print axioms rest_three

end Crown
