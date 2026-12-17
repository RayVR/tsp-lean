import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

namespace XorExpansion

open Finset

private def good {X : Type} [Fintype X] [DecidableEq X] (A B : Finset X) :
    Finset (Equiv.Perm X) :=
  (Finset.univ : Finset (Equiv.Perm X)).filter (fun p => ∀ i ∈ A, p i ∈ B)

private lemma perm_good_step {X : Type} [Fintype X] [DecidableEq X] {A B : Finset X} {a : X}
    (ha : a ∉ A) :
    (Fintype.card X - A.card) * (good (insert a A) B).card ≤
      (B.card - A.card) * (good A B).card := by
  let S : Finset (Equiv.Perm X × X) := good (insert a A) B ×ˢ (Finset.univ \ A)
  let T : Finset (Σ _ : Equiv.Perm X, X) := (good A B).sigma (fun q => B \ A.image q)
  let f : Equiv.Perm X × X → Σ _ : Equiv.Perm X, X := fun px => ⟨px.1 * Equiv.swap a px.2, px.1 a⟩
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨p, x⟩ hpx
      simp only [S, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, good,
        Finset.mem_filter] at hpx
      rcases hpx with ⟨hp, hxA⟩
      simp only [T, f, Finset.mem_sigma, good, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_image]
      refine ⟨?_, hp a (Finset.mem_insert_self a A), ?_⟩
      · intro i hiA
        have hia : i ≠ a := fun h => ha (h ▸ hiA)
        have hix : i ≠ x := fun h => hxA (h ▸ hiA)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hix]
        exact hp i (Finset.mem_insert_of_mem hiA)
      · rintro ⟨i, hiA, hiEq⟩
        have hia : i ≠ a := fun h => ha (h ▸ hiA)
        have hix : i ≠ x := fun h => hxA (h ▸ hiA)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hix] at hiEq
        exact hia (p.injective hiEq)
    · rintro ⟨p₁, x₁⟩ _ ⟨p₂, x₂⟩ _ hEq
      have hq : p₁ * Equiv.swap a x₁ = p₂ * Equiv.swap a x₂ := congrArg Sigma.fst hEq
      have hb : p₁ a = p₂ a := by
        simpa [f] using congrArg Sigma.snd hEq
      have hx : x₁ = x₂ := by
        have h1 : (p₂ * Equiv.swap a x₂) x₁ = (p₂ * Equiv.swap a x₂) x₂ := by
          calc
            (p₂ * Equiv.swap a x₂) x₁ = (p₁ * Equiv.swap a x₁) x₁ := by rw [hq]
            _ = p₁ a := by simp [Equiv.Perm.mul_apply]
            _ = p₂ a := hb
            _ = (p₂ * Equiv.swap a x₂) x₂ := by simp [Equiv.Perm.mul_apply]
        exact (p₂ * Equiv.swap a x₂).injective h1
      subst hx
      have hp : p₁ = p₂ := mul_right_cancel hq
      subst hp
      rfl
  have hS : S.card = (good (insert a A) B).card * (Fintype.card X - A.card) := by
    rw [Finset.card_product, Finset.card_sdiff (Finset.subset_univ A), Finset.card_univ]
  have hT : T.card = (good A B).card * (B.card - A.card) := by
    rw [Finset.card_sigma]
    have hconst : ∀ q ∈ good A B, (B \ A.image q).card = B.card - A.card := by
      intro q hq
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hsub : A.image q ⊆ B := Finset.image_subset_iff.mpr hq
      rw [Finset.card_sdiff hsub, Finset.card_image_of_injective A q.injective]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [hS, hT] at hle
  simpa [mul_comm] using hle

private lemma perm_good_nat_bound {X : Type} [Fintype X] [DecidableEq X] (A B : Finset X) :
    (Fintype.card X) ^ A.card * (good A B).card ≤
      Fintype.card (Equiv.Perm X) * B.card ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    simp [good]
  | @insert a A ha ih =>
    have hstep := perm_good_step (B := B) ha
    have hA : A.card < Fintype.card X := by
      have hss : A ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, ?_⟩
        intro hEq
        exact ha (hEq ▸ Finset.mem_univ a)
      simpa using Finset.card_lt_card hss
    have hB : B.card ≤ Fintype.card X := Finset.card_le_univ B
    have hfrac : Fintype.card X * (B.card - A.card) ≤ B.card * (Fintype.card X - A.card) := by
      by_cases hBA : B.card ≤ A.card
      · rw [Nat.sub_eq_zero_of_le hBA, mul_zero]
        exact Nat.zero_le _
      · have hAB : A.card ≤ B.card := Nat.le_of_not_le hBA
        have hAn : A.card ≤ Fintype.card X := le_of_lt hA
        zify [hAB, hAn]
        nlinarith
    have hpos : 0 < Fintype.card X - A.card := Nat.sub_pos_of_lt hA
    have hmul :
        (Fintype.card X - A.card) * (Fintype.card X * (good (insert a A) B).card) ≤
          (Fintype.card X - A.card) * (B.card * (good A B).card) := by
      calc
        (Fintype.card X - A.card) * (Fintype.card X * (good (insert a A) B).card)
            = Fintype.card X * ((Fintype.card X - A.card) * (good (insert a A) B).card) := by
                ring
        _ ≤ Fintype.card X * ((B.card - A.card) * (good A B).card) :=
            Nat.mul_le_mul_left _ hstep
        _ = (Fintype.card X * (B.card - A.card)) * (good A B).card := by ring
        _ ≤ (B.card * (Fintype.card X - A.card)) * (good A B).card :=
            Nat.mul_le_mul_right _ hfrac
        _ = (Fintype.card X - A.card) * (B.card * (good A B).card) := by ring
    have h1 : Fintype.card X * (good (insert a A) B).card ≤ B.card * (good A B).card :=
      Nat.le_of_mul_le_mul_left hmul hpos
    rw [Finset.card_insert_of_not_mem ha, pow_succ, pow_succ]
    calc
      (Fintype.card X ^ A.card * Fintype.card X) * (good (insert a A) B).card
          = Fintype.card X ^ A.card * (Fintype.card X * (good (insert a A) B).card) := by ring
      _ ≤ Fintype.card X ^ A.card * (B.card * (good A B).card) :=
          Nat.mul_le_mul_left _ h1
      _ = B.card * (Fintype.card X ^ A.card * (good A B).card) := by ring
      _ ≤ B.card * (Fintype.card (Equiv.Perm X) * B.card ^ A.card) :=
          Nat.mul_le_mul_left _ ih
      _ = Fintype.card (Equiv.Perm X) * (B.card ^ A.card * B.card) := by ring

/-- This theorem gives an upper bound on the number of permutations that send each element of `A` into `B`.
This number is not more than the product of `Fintype.card (Equiv.Perm X)` and `(|B| / |X|)^|A|`. -/
theorem perm_image_bound {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (A B : Finset X) :
    (((Finset.univ : Finset (Equiv.Perm X)).filter (fun p => ∀ i ∈ A, p i ∈ B)).card : ℝ) ≤
      (Fintype.card (Equiv.Perm X) : ℝ) * ((B.card : ℝ) / (Fintype.card X : ℝ))^A.card := by
  have hnat :
      ((Fintype.card X : ℝ) ^ A.card) * ((good A B).card : ℝ) ≤
        (Fintype.card (Equiv.Perm X) : ℝ) * (B.card : ℝ) ^ A.card := by
    exact_mod_cast perm_good_nat_bound A B
  have hnpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpowpos : (0 : ℝ) < (Fintype.card X : ℝ) ^ A.card := pow_pos hnpos A.card
  change ((good A B).card : ℝ) ≤ _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpowpos]
  linarith

#print axioms perm_image_bound

end XorExpansion
