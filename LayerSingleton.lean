import LayerMean

/-!
The layer-1 mean gives an upper limit for `f ∅` when most singletons have the value `f ∅`.
-/

namespace DirectedGap

open Finset

/--
The product `(1 + 16 / (B : ℝ)) * layerMean L 1 f` is an upper limit for `f ∅`.
-/
theorem layer_singleton {L B t : ℕ} (hL : 2 ≤ L) (hB : 8 ≤ B) (ht : B * t ≤ L)
    (f : Finset (Fin L) → ℝ) (hn : ∀ S, 0 ≤ f S)
    (hU : ∃ U : Finset (Fin L), U.card ≤ t ∧ ∀ j ∉ U, f {j} = f ∅) :
    f ∅ ≤ (1 + 16 / (B : ℝ)) * layerMean L 1 f := by
  rcases hU with ⟨U, hUcard, hUeq⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have htL : t ≤ L := by
    have : 1 * t ≤ B * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hmean : (L : ℝ) * layerMean L 1 f = ∑ j : Fin L, f {j} := by
    rw [layerMean, Nat.choose_one_right, mul_div_cancel₀ _ hLpos.ne']
    rw [powersetCard_one, sum_map]
    rfl
  have hcomp_sum : ((Finset.univ \ U).card : ℝ) * f ∅ ≤ ∑ j : Fin L, f {j} := by
    have hsub : ∑ j ∈ Finset.univ \ U, f {j} ≤ ∑ j : Fin L, f {j} :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hn {j})
    have hconst : ∑ j ∈ Finset.univ \ U, f {j} = ((Finset.univ \ U).card : ℝ) * f ∅ := by
      calc
        ∑ j ∈ Finset.univ \ U, f {j} = ∑ _j ∈ Finset.univ \ U, f ∅ := by
          refine sum_congr rfl fun j hj ↦ hUeq j (mem_sdiff.1 hj).2
        _ = ((Finset.univ \ U).card : ℝ) * f ∅ := by
          simp
    rwa [hconst] at hsub
  have hcard : L - t ≤ (Finset.univ \ U).card := by
    rw [card_sdiff (subset_univ U), card_univ, Fintype.card_fin]
    omega
  have hlow : ((L : ℝ) - (t : ℝ)) * f ∅ ≤ (L : ℝ) * layerMean L 1 f := by
    have hcardR : (L : ℝ) - (t : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := by
      have hcast : ((L - t : ℕ) : ℝ) = (L : ℝ) - (t : ℝ) := Nat.cast_sub htL
      rw [← hcast]
      exact_mod_cast hcard
    calc
      ((L : ℝ) - (t : ℝ)) * f ∅ ≤ ((Finset.univ \ U).card : ℝ) * f ∅ :=
        mul_le_mul_of_nonneg_right hcardR (hn ∅)
      _ ≤ ∑ j : Fin L, f {j} := hcomp_sum
      _ = (L : ℝ) * layerMean L 1 f := hmean.symm
  have hcoeff : (L : ℝ) ≤ (1 + 16 / (B : ℝ)) * ((L : ℝ) - (t : ℝ)) := by
    have hBR : (8 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hBtR : (B : ℝ) * (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht
    have hmul : (B : ℝ) * (L : ℝ) ≤ ((B : ℝ) + 16) * ((L : ℝ) - (t : ℝ)) := by
      nlinarith
    have hdiv : (L : ℝ) ≤ (((B : ℝ) + 16) / (B : ℝ)) * ((L : ℝ) - (t : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
      linarith
    have hrewrite : ((B : ℝ) + 16) / (B : ℝ) = 1 + 16 / (B : ℝ) := by
      field_simp [hBpos.ne']
    rwa [hrewrite] at hdiv
  have hfactor : (0 : ℝ) ≤ 1 + 16 / (B : ℝ) := by positivity
  have hfinal : (L : ℝ) * f ∅ ≤ (L : ℝ) * ((1 + 16 / (B : ℝ)) * layerMean L 1 f) := by
    calc
      (L : ℝ) * f ∅ ≤ (1 + 16 / (B : ℝ)) * ((L : ℝ) - (t : ℝ)) * f ∅ :=
        mul_le_mul_of_nonneg_right hcoeff (hn ∅)
      _ = (1 + 16 / (B : ℝ)) * (((L : ℝ) - (t : ℝ)) * f ∅) := by ring
      _ ≤ (1 + 16 / (B : ℝ)) * ((L : ℝ) * layerMean L 1 f) :=
        mul_le_mul_of_nonneg_left hlow hfactor
      _ = (L : ℝ) * ((1 + 16 / (B : ℝ)) * layerMean L 1 f) := by ring
  exact le_of_mul_le_mul_left hfinal hLpos

#print axioms layer_singleton

end DirectedGap
