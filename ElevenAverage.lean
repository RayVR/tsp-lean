import RailTour

/-!
# Average costs on the two endpoint cycles

At a split, each nonempty part uses the two adjacent cap edges.
An empty part uses a perfect matching on the other ten cap vertices.
-/

namespace ElevenRails

abbrev I := Fin 11

def occupied (d : I) (E : I → ℝ) (i : I) : ℝ :=
  E (i + 2 * d) + E (i + 4 * d) + E (i + 6 * d) + E (i + 8 * d)

def empty (d : I) (E : I → ℝ) (i : I) : ℝ :=
  E (i + d) + E (i + 3 * d) + E (i + 5 * d) + E (i + 7 * d) + E (i + 9 * d)

noncomputable def capTerm (d : I) (E J : I → ℝ) (ℓ : ℝ) (i : I) : ℝ :=
  (ℓ + 1) * occupied d E i + empty d E i +
    (1 + ℓ / 2) * (E i + E (i - d)) + (ℓ / 2) * J i

lemma sum_shift (E : I → ℝ) (d : I) :
    (∑ i, E (i + d)) = ∑ i, E i := by
  simpa using Equiv.sum_comp (Equiv.addRight d) E

lemma sum_occupied (d : I) (E : I → ℝ) :
    (∑ i, occupied d E i) = 4 * ∑ i, E i := by
  simp [occupied, Finset.sum_add_distrib, sum_shift]
  ring

lemma sum_empty (d : I) (E : I → ℝ) :
    (∑ i, empty d E i) = 5 * ∑ i, E i := by
  simp [empty, Finset.sum_add_distrib, sum_shift]
  ring

lemma sum_ends (d : I) (E : I → ℝ) :
    (∑ i, (E i + E (i - d))) = 2 * ∑ i, E i := by
  rw [Finset.sum_add_distrib]
  have h := sum_shift E (-d)
  simp only [sub_eq_add_neg] at h ⊢
  rw [h]
  ring

lemma cover_one (E : I → ℝ) (i : I) :
    occupied 1 E i + empty 1 E i + E i + E (i - 1) = ∑ j, E j := by
  have hn : -(1 : I) = 10 := by decide
  rw [← sum_shift E i]
  simp [occupied, empty, sub_eq_add_neg, hn, Fin.sum_univ_succ, add_comm]
  ring

lemma cover_three (E : I → ℝ) (i : I) :
    occupied 3 E i + empty 3 E i + E i + E (i - 3) = ∑ j, E j := by
  have hn : -(3 : I) = 8 := by decide
  have h₂ : (2 : I) * 3 = 6 := by decide
  have h₄ : (4 : I) * 3 = 1 := by decide
  have h₆ : (6 : I) * 3 = 7 := by decide
  have h₈ : (8 : I) * 3 = 2 := by decide
  have h₃ : (3 : I) * 3 = 9 := by decide
  have h₅ : (5 : I) * 3 = 4 := by decide
  have h₇ : (7 : I) * 3 = 10 := by decide
  have h₉ : (9 : I) * 3 = 5 := by decide
  rw [← sum_shift E i]
  simp [occupied, empty, sub_eq_add_neg, hn, h₂, h₄, h₆, h₈, h₃, h₅, h₇,
    h₉, Fin.sum_univ_succ, add_comm]
  ring

lemma capTerm_div (d : I) (hd : d = 1 ∨ d = 3) (E J : I → ℝ) (l : I → ℝ)
    (hl : ∀ i, 0 < l i) :
    (∑ i, capTerm d E J (l i) i / l i) =
      (5 + ∑ i, 1 / l i) * (∑ i, E i) + (∑ i, J i) / 2 := by
  have hcover (i : I) :
      occupied d E i + empty d E i + E i + E (i - d) = ∑ j, E j := by
    rcases hd with rfl | rfl
    · exact cover_one E i
    · exact cover_three E i
  have hterm (i : I) :
      capTerm d E J (l i) i / l i =
        occupied d E i + (1 / l i) * (∑ j, E j) +
          (E i + E (i - d)) / 2 + J i / 2 := by
    rw [← hcover i]
    dsimp [capTerm]
    field_simp [ne_of_gt (hl i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_occupied]
  have hweight : (∑ i, (1 / l i) * (∑ j, E j)) =
      (∑ i, 1 / l i) * (∑ j, E j) :=
    (Finset.sum_mul Finset.univ (fun i => 1 / l i) (∑ j, E j)).symm
  have hends : (∑ i, (E i + E (i - d)) / 2) =
      (∑ i, (E i + E (i - d))) / 2 :=
    (Finset.sum_div Finset.univ (fun i => E i + E (i - d)) 2).symm
  have hJ : (∑ i, J i / 2) = (∑ i, J i) / 2 :=
    (Finset.sum_div Finset.univ J 2).symm
  rw [hweight, hends, sum_ends, hJ]
  ring

theorem eleven_average (A Z E F J R l : I → ℝ) (m : ℝ) (hl : ∀ i, 0 < l i)
    (h : ∀ i,
      (l i + 2) * m ≤ l i * Z i + 2 * A i +
        (l i + 2) * ((∑ j, A j) - A i) + capTerm 1 E J (l i) i +
          capTerm 3 F R (l i) i) :
    let B : ℝ := 11 + 2 * ∑ i, 1 / l i
    B * m ≤ (B - 1) * ((∑ i, A i) + ((∑ i, E i) + ∑ i, F i) / 2) +
      (∑ i, Z i) + ((∑ i, J i) + ∑ i, R i) / 2 := by
  dsimp only
  have hi (i : I) :
      (1 + 2 / l i) * m ≤ Z i + (1 + 2 / l i) * (∑ j, A j) - A i +
        capTerm 1 E J (l i) i / l i + capTerm 3 F R (l i) i / l i := by
    have hdiv := div_le_div_of_nonneg_right (h i) (le_of_lt (hl i))
    calc
      (1 + 2 / l i) * m = ((l i + 2) * m) / l i := by
        field_simp [ne_of_gt (hl i)]
      _ ≤ (l i * Z i + 2 * A i +
          (l i + 2) * ((∑ j, A j) - A i) + capTerm 1 E J (l i) i +
            capTerm 3 F R (l i) i) / l i := hdiv
      _ = Z i + (1 + 2 / l i) * (∑ j, A j) - A i +
          capTerm 1 E J (l i) i / l i + capTerm 3 F R (l i) i / l i := by
        field_simp [ne_of_gt (hl i)]
        all_goals ring
  have hsum := Finset.sum_le_sum fun i (_hi : i ∈ Finset.univ) => hi i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hE := capTerm_div 1 (Or.inl rfl) E J l hl
  have hF := capTerm_div 3 (Or.inr rfl) F R l hl
  rw [hE, hF] at hsum
  have hmul (f : I → ℝ) (a : ℝ) : (∑ i, f i * a) = (∑ i, f i) * a :=
    (Finset.sum_mul Finset.univ f a).symm
  rw [hmul (fun i => 1 + 2 / l i) m,
    hmul (fun i => 1 + 2 / l i) (∑ j, A j)] at hsum
  have hcoef : (∑ i, (1 + 2 / l i)) = 11 + 2 * (∑ i, 1 / l i) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_mul, ← Finset.mul_sum]
    ring
  rw [hcoef] at hsum
  calc
    (11 + 2 * ∑ i, 1 / l i) * m ≤
        (∑ i, Z i) + (11 + 2 * ∑ i, 1 / l i) * (∑ j, A j) - (∑ j, A j) +
          ((5 + ∑ i, 1 / l i) * (∑ i, E i) + (∑ i, J i) / 2) +
            ((5 + ∑ i, 1 / l i) * (∑ i, F i) + (∑ i, R i) / 2) := hsum
    _ = (11 + 2 * ∑ i, 1 / l i - 1) *
          ((∑ i, A i) + ((∑ i, E i) + ∑ i, F i) / 2) +
            (∑ i, Z i) + ((∑ i, J i) + ∑ i, R i) / 2 := by ring

end ElevenRails

#print axioms ElevenRails.eleven_average
