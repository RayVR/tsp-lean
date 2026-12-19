import TightDualPrices
import TightSpan

/-!
# Laminar tight-cut prices on the support

An optimum `x` of the subtour LP for a symmetric metric `c` has nonnegative prices on a laminar
family of tight cuts.
Each tight cut with a positive price does not contain the root vertex `r`.
On each edge in the support of `x`, the sum of these cut prices is equal to `c`.
-/

namespace TightPrice

open Finset FractionalCuts CutObjectives
open scoped BigOperators

/-- An optimum `x` of the subtour LP for a symmetric metric `c` has nonnegative prices on tight
cuts that do not contain `r`.
On the support of `x`, the sum of these cut prices is equal to `c`.
The family of cuts with positive prices is laminar. -/
theorem exists_laminar_prices {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x) (hc : ∀ i j, c i j = c j i) (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (r : V) :
    ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∀ S, 0 < p S → IsTightCut x S ∧ r ∉ S) ∧
      (∀ i j, x i j ≠ 0 → c i j = ∑ S, p S * delta S i j) ∧
      (∀ A B, 0 < p A → 0 < p B → Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) := by
  classical
  obtain ⟨p₀, hp₀_nonneg, hp₀_tight, hp₀_rep⟩ := exists_prices hx hc htri hmin r
  let M : ℝ := ∑ S : Finset V, p₀ S
  let K : Set (Finset V → ℝ) :=
    {p | (∀ S, 0 ≤ p S) ∧
      (∀ S, ¬(IsTightCut x S ∧ r ∉ S) → p S = 0) ∧
      (∀ i j, x i j ≠ 0 → c i j = ∑ S, p S * delta S i j) ∧
      (∑ S, p S = M)}
  have hp₀K : p₀ ∈ K := by
    refine ⟨hp₀_nonneg, ?_, hp₀_rep, rfl⟩
    intro S hnot
    have hle : p₀ S ≤ 0 := by
      by_contra hlt
      exact hnot (hp₀_tight S (not_le.mp hlt))
    exact le_antisymm hle (hp₀_nonneg S)
  let box : Set (Finset V → ℝ) := Set.pi Set.univ fun _ : Finset V => Set.Icc (0 : ℝ) M
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_sub : K ⊆ box := by
    intro p hpK S _
    refine ⟨hpK.1 S, ?_⟩
    rw [← hpK.2.2.2]
    exact Finset.single_le_sum (fun T _ => hpK.1 T) (Finset.mem_univ S)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : Finset V → ℝ | ∀ S, 0 ≤ p S} := by
      simpa only [Set.setOf_forall] using
        isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)
    have h2 : IsClosed {p : Finset V → ℝ | ∀ S, ¬(IsTightCut x S ∧ r ∉ S) → p S = 0} := by
      simpa only [Set.setOf_forall] using
        isClosed_iInter fun S =>
          isClosed_iInter fun _ => isClosed_eq (continuous_apply S) continuous_const
    have h3 : IsClosed {p : Finset V → ℝ |
        ∀ i j, x i j ≠ 0 → c i j = ∑ S, p S * delta S i j} := by
      simpa only [Set.setOf_forall] using
        isClosed_iInter fun i =>
          isClosed_iInter fun j =>
            isClosed_iInter fun _ =>
              isClosed_eq continuous_const
                (continuous_finset_sum _ fun S _ => (continuous_apply S).mul continuous_const)
    have h4 : IsClosed {p : Finset V → ℝ | ∑ S, p S = M} :=
      isClosed_eq (continuous_finset_sum _ fun S _ => continuous_apply S) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
  let Φ : (Finset V → ℝ) → ℝ := fun p => ∑ S : Finset V, p S * (S.card : ℝ)
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sum _ fun S _ => (continuous_apply S).mul continuous_const
  obtain ⟨p, hpK, hp_min⟩ := hK_compact.exists_isMinOn ⟨p₀, hp₀K⟩ hΦ_cont.continuousOn
  have hp_tight : ∀ S, 0 < p S → IsTightCut x S ∧ r ∉ S := by
    intro S hpos
    by_contra hnot
    have h0 := hpK.2.1 S hnot
    linarith
  refine ⟨p, hpK.1, hp_tight, hpK.2.2.1, ?_⟩
  intro A B hpA hpB
  by_contra hcross
  have hd : ¬Disjoint A B := fun h => hcross (Or.inl h)
  have hs : ¬A ⊆ B := fun h => hcross (Or.inr (Or.inl h))
  have ht : ¬B ⊆ A := fun h => hcross (Or.inr (Or.inr h))
  have hAB_ne : A ≠ B := fun h => hs (by rw [h])
  obtain ⟨hA_tight, hrA⟩ := hp_tight A hpA
  obtain ⟨hB_tight, hrB⟩ := hp_tight B hpB
  obtain ⟨hAB_tight, hBA_tight, hdelta⟩ :=
    FractionalCuts.tight_difference_cost hx hA_tight hB_tight hd hs ht
  have hrAB : r ∉ A \ B := fun h => hrA (Finset.mem_sdiff.mp h).1
  have hrBA : r ∉ B \ A := fun h => hrB (Finset.mem_sdiff.mp h).1
  let ε : ℝ := min (p A) (p B)
  have hε_pos : 0 < ε := lt_min hpA hpB
  have hε_le_A : ε ≤ p A := min_le_left _ _
  have hε_le_B : ε ≤ p B := min_le_right _ _
  let q : Finset V → ℝ := fun S =>
    p S - (if S = A then ε else 0) - (if S = B then ε else 0) +
      (if S = A \ B then ε else 0) + (if S = B \ A then ε else 0)
  have hq_nonneg : ∀ S, 0 ≤ q S := by
    intro S
    dsimp only [q]
    have hadd1 : 0 ≤ (if S = A \ B then ε else 0) := by
      split_ifs <;> linarith
    have hadd2 : 0 ≤ (if S = B \ A then ε else 0) := by
      split_ifs <;> linarith
    by_cases hSA : S = A
    · subst hSA
      simp only [ite_true, hAB_ne, ite_false, sub_zero]
      linarith
    · by_cases hSB : S = B
      · subst hSB
        simp only [hSA, ite_false, ite_true, sub_zero]
        linarith
      · simp only [hSA, hSB, ite_false, sub_zero]
        linarith [hpK.1 S]
  have hq_zero : ∀ S, ¬(IsTightCut x S ∧ r ∉ S) → q S = 0 := by
    intro S hnot
    have hp0 : p S = 0 := hpK.2.1 S hnot
    have hSA : S ≠ A := fun h => hnot (h ▸ ⟨hA_tight, hrA⟩)
    have hSB : S ≠ B := fun h => hnot (h ▸ ⟨hB_tight, hrB⟩)
    have hSAB : S ≠ A \ B := fun h => hnot (h ▸ ⟨hAB_tight, hrAB⟩)
    have hSBA : S ≠ B \ A := fun h => hnot (h ▸ ⟨hBA_tight, hrBA⟩)
    simp [q, hp0, hSA, hSB, hSAB, hSBA]
  have hq_sum_weight : ∀ f : Finset V → ℝ,
      (∑ S, q S * f S) =
        (∑ S, p S * f S) - ε * f A - ε * f B + ε * f (A \ B) + ε * f (B \ A) := by
    intro f
    have hterm : ∀ S : Finset V,
        q S * f S =
          p S * f S - (if S = A then ε * f S else 0) - (if S = B then ε * f S else 0) +
            (if S = A \ B then ε * f S else 0) + (if S = B \ A then ε * f S else 0) := by
      intro S
      dsimp only [q]
      split_ifs <;> ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hq_rep : ∀ i j, x i j ≠ 0 → c i j = ∑ S, q S * delta S i j := by
    intro i j hij
    rw [hq_sum_weight (fun S => delta S i j), ← hpK.2.2.1 i j hij]
    linear_combination ε * hdelta i j hij
  have hq_total : ∑ S, q S = M := by
    have h1 := hq_sum_weight (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1, hpK.2.2.2]
    ring
  have hqK : q ∈ K := ⟨hq_nonneg, hq_zero, hq_rep, hq_total⟩
  have hΦ_le : Φ p ≤ Φ q := hp_min hqK
  have hΦ_q : Φ q =
      Φ p - ε * (A.card : ℝ) - ε * (B.card : ℝ) +
        ε * ((A \ B).card : ℝ) + ε * ((B \ A).card : ℝ) :=
    hq_sum_weight (fun S => (S.card : ℝ))
  have hcardA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hcardB : (B \ A).card + (A ∩ B).card = B.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter B A
  have hcardA_r : ((A \ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hcardA
  have hcardB_r : ((B \ A).card : ℝ) + ((A ∩ B).card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hcardB
  obtain ⟨v, hvA, hvB⟩ := Finset.not_disjoint_iff.mp hd
  have hinter_pos : (0 : ℝ) < ((A ∩ B).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩)
  have hdrop : 0 < 2 * ε * ((A ∩ B).card : ℝ) := by positivity
  have hΦ_eq : Φ q = Φ p - 2 * ε * ((A ∩ B).card : ℝ) := by
    linear_combination hΦ_q + ε * hcardA_r + ε * hcardB_r
  linarith

#print axioms exists_laminar_prices

end TightPrice
