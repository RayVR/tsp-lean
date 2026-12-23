import TerminalSearch.CutCost

/-!
# One extra repair when a sample misses both edges of a pair
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical symmDiff
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

private theorem count_miss (Y M : Finset E) (hm : M.card = 2) :
    2 * (if ¬ (Yᶜ ∩ M).Nonempty then 1 else 0) + (if Odd (Y ∩ M).card then 1 else 0) =
      (Y ∩ M).card := by
  have he : (Yᶜ ∩ M).Nonempty ↔ (Y ∩ M).card < 2 := by
    have hd : M \ Y = Yᶜ ∩ M := by ext a; simp [and_comm]
    have := card_sdiff_add_card_inter M Y
    rw [hd,inter_comm M Y] at this
    rw [← card_pos]
    omega
  simp only [he]
  have hle := card_le_card (inter_subset_right (s₁ := Y) (s₂ := M))
  generalize (Y ∩ M).card = k at *
  have h : k ≤ 2 := by omega
  interval_cases k <;> decide

omit [Fintype E] in
private theorem total_edges {q : ℕ} (Y : Fin (3 * q) → Finset E)
    (a : E → ℕ) (ha : ∀ e, (∑ k, if e ∈ Y k then 1 else 0) = q * a e)
    (M : Finset E) : (∑ i, (Y i ∩ M).card) = q * ∑ e ∈ M, a e := by
  have heq (k) : (Y k ∩ M).card = ∑ e ∈ M, if e ∈ Y k then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul, mul_one]
  simp_rw [heq]
  rw [sum_comm, sum_congr rfl (fun e _ => ha e), mul_sum]

omit [DecidableEq J] in
private theorem mark_total {q : ℕ} (v : J → V) (M : J → Finset E)
    (hm : ∀ j, (M j).card = 2)
    (Y : Fin (3 * q) → Finset E) (a : E → ℕ)
    (ha : ∀ e, (∑ k, if e ∈ Y k then 1 else 0) = q * a e)
    (hlo : ∀ j, ∀ e ∈ M j, a e ≤ 1)
    (hc : ∀ j, 2 * q ≤ (∑ k, if Odd (Y k ∩ M j).card then 1 else 0) + q * pairLoss g (v j)) :
    2 * (∑ i, (univ.filter fun j => ¬ ((Y i)ᶜ ∩ M j).Nonempty).card) ≤
      q * (∑ j, pairLoss g (v j)) := by
  simp only [card_filter]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have hh := hc j
  have hs : (∑ e ∈ M j, a e) ≤ 2 := by
    apply le_trans (sum_le_sum (fun e he => hlo j e he))
    simp [hm]
  have he := total_edges Y a ha (M j)
  have ht := sum_congr (s₁ := (univ : Finset (Fin (3 * q)))) rfl
    (fun i _ => count_miss (Y i) (M j) (hm j))
  rw [sum_add_distrib, ←mul_sum] at ht
  have hm' := Nat.mul_le_mul_left q hs
  omega


omit [DecidableEq J] in
/-- A physical edge pays for a loss of frequency. A pair pays for a missed connection.
Each missed pair needs at most one new doubled edge. -/
theorem sample_with_repairs {q : ℕ} (hq : 0 < q)
    (v : J → V) (M : J → Finset E) (hm : ∀ j, (M j).card = 2)
    (I : Finset V) (hi : ∀ j, v j ∈ I) (hv : Function.Injective v)
    (A R : Finset E) (hM : ∀ j, M j ⊆ A) (hR : R ⊆ A)
    (Y : Fin (3 * q) → Finset E) (heven : ∀ i, EvenState g (Y i)) (a : E → ℕ)
    (ha : ∀ e, (∑ k, if e ∈ Y k then 1 else 0) = q * a e)
    (hlo : ∀ e ∈ A, a e ≤ 1)
    (hhi : ∀ e, 2 ≤ a e + (if e ∈ A then 1 else 0) + edgeLoss g e)
    (hc : ∀ j, 2 * q ≤ (∑ k, if Odd (Y k ∩ M j).card then 1 else 0) + q * pairLoss g (v j)) :
    ∃ Z : Finset E, EvenState g Z ∧
      3 * (Zᶜ.card + 2 * (R ∩ Z).card +
        2 * (univ.filter fun j => ¬ (Zᶜ ∩ M j).Nonempty).card) ≤
        Fintype.card E + A.card + 2 * R.card + cutLoss g I := by
  have hMsum := mark_total v M hm Y a ha (fun j e he => hlo e (hM j he)) hc
  have hcost : (∑ j, pairLoss g (v j)) ≤ ∑ i ∈ I, pairLoss g i := by
    rw [← sum_image hv.injOn]
    refine sum_le_sum_of_subset ?_
    exact image_subset_iff.mpr (fun j _ => hi j)
  replace hMsum := hMsum.trans (Nat.mul_le_mul_left q hcost)
  have hRs : (∑ k, (R ∩ Y k).card) ≤ q * R.card := by
    simp_rw [inter_comm R]
    rw [total_edges Y a ha]
    exact Nat.mul_le_mul_left q ((sum_le_sum (fun e he => hlo e (hR he))).trans (by simp))
  have hE := total_edges Y a ha univ
  simp only [inter_univ] at hE
  have hcom : (∑ k, (Y k)ᶜ.card) + (∑ k, (Y k).card) = 3 * (q * Fintype.card E) := by
    rw [add_comm, ←sum_add_distrib]
    simp only [card_add_card_compl, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hsum := sum_le_sum (s := univ) (fun e _ => hhi e)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter] at hsum
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at hsum
  have hpri := Nat.mul_le_mul_left q hsum
  rw [mul_add,mul_add,←mul_assoc q _ 2] at hpri
  have havg :
      (∑ k, 3 * ((Y k)ᶜ.card + 2 * (R ∩ Y k).card +
        2 * (univ.filter fun j => ¬ ((Y k)ᶜ ∩ M j).Nonempty).card)) ≤
      ∑ _k : Fin (3 * q), (Fintype.card E + A.card + 2 * R.card + cutLoss g I) := by
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_assoc,cutLoss]
    apply Nat.mul_le_mul_left
    simp only [mul_add, mul_left_comm q 2]
    omega
  letI : Nonempty (Fin (3 * q)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k,_,hk⟩ := exists_le_of_sum_le
    (univ_nonempty : (univ : Finset (Fin (3 * q))).Nonempty) havg
  exact ⟨Y k, heven k, hk⟩

#print axioms sample_with_repairs

end
end RailBridge.Paired
