import MatchingCoupling
import MatchingContraction
import MatchingPorts

/-!
# Join of contracted matching mixtures

Compatible mixtures on the two contracted sides combine into one mixture.
-/

namespace OddMatching

open Finset FractionalCuts

noncomputable section

/-- A coupling of the two mixtures gives a mixture for the point before contraction. -/
theorem join_shrinks {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : Point x) (S : Finset V)
    (ha : Mixture (shrink x S)) (hb : Mixture (shrink x Sᶜ)) : Mixture x := by
  classical
  rcases ha with ⟨I, hI, p, M, hp, hpsum, hM, hAvalue⟩
  rcases hb with ⟨J, hJ, q, N, hq, hqsum, hN, hBvalue⟩
  choose u hu using fun i => (hM i).port
  choose v hv using fun j => (hN j).port
  let D : ↑S → ↑Sᶜ → ℝ := fun a b => x a b / 2
  have hD (a : ↑S) (b : ↑Sᶜ) : 0 ≤ D a b := div_nonneg (hx.nonneg a b) (by norm_num)
  have hrow (a : ↑S) :
      ∑ b, D a b = ∑ i, if u i = a then p i else 0 := by
    calc
      ∑ b, D a b = (∑ b : ↑Sᶜ, x a b) / 2 := by
        unfold D
        rw [sum_div]
      _ = shrink x S (some a) none / 2 := by
        simp only [shrink]
        rw [sum_coe_sort]
      _ = (∑ i, p i * M i (some a) none) / 2 := by rw [hAvalue]
      _ = ∑ i, if u i = a then p i else 0 := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        rw [hu]
        by_cases hi : u i = a
        · simp [hi]
        · simp [hi]
  have hcol (b : ↑Sᶜ) :
      ∑ a, D a b = ∑ j, if v j = b then q j else 0 := by
    calc
      ∑ a, D a b = (∑ a : ↑S, x a b) / 2 := by
        unfold D
        rw [sum_div]
      _ = (∑ a : ↑S, x b a) / 2 := by
        apply congrArg (fun z : ℝ => z / 2)
        apply sum_congr rfl
        intro a _
        exact hx.symm a b
      _ = shrink x Sᶜ (some b) none / 2 := by
        simp only [shrink]
        rw [sum_coe_sort, compl_compl]
      _ = (∑ j, q j * N j (some b) none) / 2 := by rw [hBvalue]
      _ = ∑ j, if v j = b then q j else 0 := by
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        rw [hv]
        by_cases hj : v j = b
        · simp [hj]
        · simp [hj]
  obtain ⟨w, hw, hwrow, hwcol, hwblock⟩ :=
    coupling p q u v D hp hq hD hrow hcol
  let K : I × J → (↑S ⊕ ↑Sᶜ) → (↑S ⊕ ↑Sᶜ) → ℝ :=
    fun ij => HalfCuts.splice (M ij.1) (N ij.2)
  have hK (ij : I × J) : Atom (K ij) := (hM ij.1).splice (hN ij.2)
  have hweights : (∑ ij : I × J, w ij.1 ij.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hwrow]
    exact hpsum
  have hleft (a a' : ↑S) :
      (∑ ij : I × J, w ij.1 ij.2 * K ij (.inl a) (.inl a')) = x a a' := by
    rw [Fintype.sum_prod_type]
    simp only [K, HalfCuts.splice]
    calc
      ∑ i, ∑ j, w i j * M i (some a) (some a') =
          ∑ i, p i * M i (some a) (some a') := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul, hwrow]
      _ = shrink x S (some a) (some a') := hAvalue _ _
      _ = x a a' := rfl
  have hright (b b' : ↑Sᶜ) :
      (∑ ij : I × J, w ij.1 ij.2 * K ij (.inr b) (.inr b')) = x b b' := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [K, HalfCuts.splice]
    calc
      ∑ j, ∑ i, w i j * N j (some b) (some b') =
          ∑ j, q j * N j (some b) (some b') := by
        apply sum_congr rfl
        intro j _
        rw [← sum_mul, hwcol]
      _ = shrink x Sᶜ (some b) (some b') := hBvalue _ _
      _ = x b b' := rfl
  have hcross (a : ↑S) (b : ↑Sᶜ) :
      (∑ ij : I × J, w ij.1 ij.2 * K ij (.inl a) (.inr b)) = x a b := by
    rw [Fintype.sum_prod_type]
    simp only [K, HalfCuts.splice]
    have hterm (i : I) (j : J) :
        w i j * (M i (some a) none * N j (some b) none / 2) =
          2 * (if u i = a ∧ v j = b then w i j else 0) := by
      rw [hu, hv]
      by_cases hi : u i = a
      all_goals by_cases hj : v j = b
      all_goals simp [hi, hj]
      all_goals ring
    simp_rw [hterm]
    calc
      ∑ i, ∑ j, 2 * (if u i = a ∧ v j = b then w i j else 0) =
          2 * (∑ i, ∑ j, if u i = a ∧ v j = b then w i j else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
      _ = 2 * D a b := by rw [hwblock]
      _ = x a b := by
        unfold D
        ring
  have hcross' (b : ↑Sᶜ) (a : ↑S) :
      (∑ ij : I × J, w ij.1 ij.2 * K ij (.inr b) (.inl a)) = x b a := by
    rw [Fintype.sum_prod_type]
    simp only [K, HalfCuts.splice]
    have hterm (i : I) (j : J) :
        w i j * (M i (some a) none * N j (some b) none / 2) =
          2 * (if u i = a ∧ v j = b then w i j else 0) := by
      rw [hu, hv]
      by_cases hi : u i = a
      all_goals by_cases hj : v j = b
      all_goals simp [hi, hj]
      all_goals ring
    simp_rw [hterm]
    calc
      ∑ i, ∑ j, 2 * (if u i = a ∧ v j = b then w i j else 0) =
          2 * (∑ i, ∑ j, if u i = a ∧ v j = b then w i j else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
      _ = 2 * D a b := by rw [hwblock]
      _ = x b a := by
        unfold D
        rw [hx.symm]
        ring
  have hmix : Mixture (fun z z' : ↑S ⊕ ↑Sᶜ =>
      x (z.elim Subtype.val Subtype.val) (z'.elim Subtype.val Subtype.val)) := by
    refine ⟨I × J, inferInstance, fun ij => w ij.1 ij.2, K, ?_, hweights, hK, ?_⟩
    · intro ij
      exact hw ij.1 ij.2
    · rintro (a | b) (a' | b')
      · exact hleft a a'
      · exact hcross a b'
      · exact hcross' b a'
      · exact hright b b'
  let E : ↑S ⊕ ↑Sᶜ ≃ V :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun v =>
      show v ∈ Sᶜ ↔ v ∉ S from mem_compl))).trans (Equiv.sumCompl (fun v => v ∈ S))
  have hrelabeled := hmix.relabel E.symm
  have hdecode (z : V) : (E.symm z).elim Subtype.val Subtype.val = z := by
    have hE (w : ↑S ⊕ ↑Sᶜ) : w.elim Subtype.val Subtype.val = E w := by cases w <;> rfl
    exact (hE _).trans (E.apply_symm_apply _)
  simpa only [hdecode] using hrelabeled

#print axioms join_shrinks

end

end OddMatching
