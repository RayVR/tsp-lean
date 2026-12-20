import ParityMixture

namespace RailBridge

open Finset

noncomputable section

variable {I D E V : Type} [Fintype I] [Fintype D] [Nonempty D]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : E → V × V} {T : I × D → Finset E} {p : I → ℝ} {b : E → ℝ}

omit [Nonempty D] [Fintype E] in
/-- One sum of connection budgets covers all colors. -/
theorem color_partition_budget (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! d, e ∈ T (i, d))
    (hb : PartitionBounds (fun _ => g) T (fun a => p a.1) b) :
    ParityBounds g T (fun a => p a.1 / (Fintype.card D : ℝ))
      (fun e => (1 + 2 * b e) / (Fintype.card D : ℝ)) := by
  have huse (e : E) :
      Use (fun a => p a.1 / (Fintype.card D : ℝ)) T e = 1 / (Fintype.card D : ℝ) := by
    unfold Use
    rw [Fintype.sum_prod_type]
    have hinner (i : I) :
        (∑ d : D, if e ∈ T (i, d) then p i / (Fintype.card D : ℝ) else 0) =
        p i / (Fintype.card D : ℝ) := by
      obtain ⟨d, hd, huniq⟩ := hu i e
      rw [Finset.sum_eq_single d]
      · exact if_pos hd
      · intro d' _ hne
        exact if_neg fun h => hne (huniq d' h)
      · intro h
        exact absurd (mem_univ d) h
    simp_rw [hinner]
    rw [← sum_div, hp1]
  rw [parity_bounds_iff]
  intro P h hh
  have hpart := hb P h hh
  have hcard : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hdiv :
      (∑ a : I × D, p a.1 / (Fintype.card D : ℝ) * (((univ.image (h a)).card - 1 : ℕ) : ℝ)) =
      (∑ a : I × D, p a.1 * (((univ.image (h a)).card - 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    ring
  have hrhs :
      (∑ e ∈ P, ((1 + 2 * b e) / (Fintype.card D : ℝ) -
        Use (fun a => p a.1 / (Fintype.card D : ℝ)) T e) / 2) =
      (∑ e ∈ P, b e) / (Fintype.card D : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [huse e]
    ring
  rw [hdiv, hrhs]
  exact div_le_div_of_nonneg_right hpart hcard

open TSPRealTours in
/-- A color partition with joint connection budgets gives one mixture of tours for all metrics. -/
theorem color_partition_mixture [Nontrivial V] (r : V) (hall : Connected g univ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! d, e ∈ T (i, d))
    (he : ∀ a, EvenState g (T a))
    (hb : PartitionBounds (fun _ => g) T (fun a => p a.1) b) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        ∑ e, (1 + 2 * b e) / (Fintype.card D : ℝ) * c (g e).1 (g e).2 := by
  have hp' : ∀ a : I × D, 0 ≤ p a.1 / (Fintype.card D : ℝ) :=
    fun a => div_nonneg (hp a.1) (Nat.cast_nonneg _)
  have hp1' : ∑ a : I × D, p a.1 / (Fintype.card D : ℝ) = 1 := by
    have hcard : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard, hp1]
  exact parity_mixture r hall hp' hp1' he (color_partition_budget hp1 hu hb)

#print axioms color_partition_budget
#print axioms color_partition_mixture

end
end RailBridge
