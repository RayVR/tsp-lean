import Hexagon

/-!
# A correction for a heavy slot with excess load

The local bounds on each set of two slots permit at most one slot with excess load.
In one ninth of the walks, omit that slot and double the other five edges of the cycle.
-/

namespace Hexagon

open Finset

/-- Select legal corrections to meet the unit and heavy limits. -/
theorem corrections {J : Type} [Fintype J] (k : ℕ) (hk : Fintype.card J = 9*k)
    (d : J → Slot → ℕ)
    (ha : ∀ j, pair (d j) = none → ∀ i, d j i = 0 ∨ d j i = 2)
    (hb : ∀ j, ∃ i, 0 < d j i)
    (hc : ∀ i, (∑ j, d j i) ≤ 8*k) :
    ∃ q : J → Option Slot, (∀ j, Legal (d j) (q j)) ∧
      (∑ j, if pair (d j) = none then (if q j = none then 8 else 16) else 10) ≤ 96*k ∧
      ∀ i, (∑ j, ((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
        (if q j = none then 0 else 8) - (if q j = some i then 16 else 0))) ≤ 64*k := by
  classical
  let S_none : Finset J := univ.filter (fun j => pair (d j) = none)
  let S_pair : Finset J := univ.filter (fun j => pair (d j) ≠ none)
  let z : ℕ := S_pair.card
  let B (i : Slot) : Finset J := univ.filter (fun j => pair (d j) = none ∧ d j i = 2)
  let b (i : Slot) : ℕ := (B i).card
  have hcard : (univ : Finset J).card = 9 * k := by
    simpa using hk
  have hz_add : S_none.card + z = 9 * k := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset J)) (p := fun j => pair (d j) = none)
    simpa [S_none, S_pair, z, hcard] using h
  have hb_le : ∀ i, b i ≤ 4 * k := by
    intro i
    have h1 : 2 * b i = ∑ j ∈ B i, d j i := by
      calc
        2 * b i = ∑ _j ∈ B i, 2 := by simp [b, mul_comm]
        _ = ∑ j ∈ B i, d j i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [B, mem_filter, mem_univ, true_and] at hj
          exact hj.2.symm
    have h2 : ∑ j ∈ B i, d j i ≤ ∑ j : J, d j i :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    have h3 := hc i
    omega
  have hcover : S_none.card ≤ b 0 + b 1 + b 2 := by
    have hsub : S_none ⊆ B 0 ∪ B 1 ∪ B 2 := by
      intro j hj
      simp only [S_none, mem_filter, mem_univ, true_and] at hj
      obtain ⟨i, hi⟩ := hb j
      have hdi : d j i = 2 := by
        rcases ha j hj i with h0 | h2
        · omega
        · exact h2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (by simpa [B, hj] using hdi))
      · exact mem_union_left _ (mem_union_right _ (by simpa [B, hj] using hdi))
      · exact mem_union_right _ (by simpa [B, hj] using hdi)
    calc
      S_none.card ≤ (B 0 ∪ B 1 ∪ B 2).card := card_le_card hsub
      _ ≤ (B 0 ∪ B 1).card + (B 2).card := card_union_le _ _
      _ ≤ (B 0).card + (B 1).card + (B 2).card := Nat.add_le_add_right (card_union_le _ _) _
      _ = b 0 + b 1 + b 2 := rfl
  have hslot : ∀ s : Slot, s = 0 ∨ s = 1 ∨ s = 2 := by
    intro s
    fin_cases s <;> simp
  have hpair_b : ∀ i₀ i : Slot, i ≠ i₀ → 5 * k ≤ b i₀ + b i + z := by
    intro i₀ i hne
    have h0 := hb_le 0
    have h1 := hb_le 1
    have h2 := hb_le 2
    rcases hslot i₀ with rfl | rfl | rfl <;> rcases hslot i with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | omega
  have hunit_base : (∑ j : J, if pair (d j) = none then 8 else 10) = 72 * k + 2 * z := by
    have hpt : ∀ j : J,
        (if pair (d j) = none then 8 else 10) = 8 + (if pair (d j) ≠ none then 2 else 0) := by
      intro j
      by_cases h : pair (d j) = none <;> simp [h]
    calc
      (∑ j : J, if pair (d j) = none then 8 else 10)
          = ∑ j : J, (8 + if pair (d j) ≠ none then 2 else 0) := Finset.sum_congr rfl fun j _ => hpt j
      _ = (∑ _j : J, 8) + ∑ j : J, if pair (d j) ≠ none then 2 else 0 := Finset.sum_add_distrib
      _ = 72 * k + 2 * z := by
        simp [S_pair, z, hcard, Finset.sum_ite, mul_comm]
        omega
  have hheavy_base : ∀ i : Slot,
      (∑ j : J, if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
        2 * z + 8 * b i = 72 * k := by
    intro i
    have hpt : ∀ j : J,
        (if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
          (if pair (d j) ≠ none then 2 else 0) +
          (if pair (d j) = none ∧ d j i = 2 then 8 else 0) = 8 := by
      intro j
      by_cases hp : pair (d j) = none
      · by_cases hd : d j i = 2 <;> simp [hp, hd]
      · simp [hp]
    have hsum :
        (∑ j : J, ((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
          (if pair (d j) ≠ none then 2 else 0) +
          (if pair (d j) = none ∧ d j i = 2 then 8 else 0))) = 72 * k := by
      calc
        _ = ∑ _j : J, 8 := Finset.sum_congr rfl fun j _ => hpt j
        _ = 72 * k := by simp [hcard]; omega
    have h1 : (∑ j : J, if pair (d j) ≠ none then 2 else 0) = 2 * z := by
      simp [S_pair, z, Finset.sum_ite, mul_comm]
    have h2 : (∑ j : J, if pair (d j) = none ∧ d j i = 2 then 8 else 0) = 8 * b i := by
      simp [B, b, Finset.sum_ite, mul_comm]
    simp only [Finset.sum_add_distrib, h1, h2] at hsum
    exact hsum
  by_cases hlow : ∃ i₀ : Slot, 4 * b i₀ + z < 4 * k
  · obtain ⟨i₀, hi₀⟩ := hlow
    let A : Finset J := univ.filter (fun j => pair (d j) = none ∧ d j i₀ = 0)
    have hA_card : A.card + b i₀ + z = 9 * k := by
      have hpt : ∀ j : J,
          (if pair (d j) = none ∧ d j i₀ = 0 then 1 else 0) +
            (if pair (d j) = none ∧ d j i₀ = 2 then 1 else 0) +
            (if pair (d j) ≠ none then 1 else 0) = 1 := by
        intro j
        by_cases hp : pair (d j) = none
        · rcases ha j hp i₀ with h | h <;> simp [hp, h]
        · simp [hp]
      have hsum :
          (∑ j : J, ((if pair (d j) = none ∧ d j i₀ = 0 then 1 else 0) +
            (if pair (d j) = none ∧ d j i₀ = 2 then 1 else 0) +
            (if pair (d j) ≠ none then 1 else 0))) = 9 * k := by
        calc
          _ = ∑ _j : J, 1 := Finset.sum_congr rfl fun j _ => hpt j
          _ = 9 * k := by simp [hcard]
      have h1 : (∑ j : J, if pair (d j) = none ∧ d j i₀ = 0 then 1 else 0) = A.card := by
        simp [A, Finset.sum_ite]
      have h2 : (∑ j : J, if pair (d j) = none ∧ d j i₀ = 2 then 1 else 0) = b i₀ := by
        simp [B, b, Finset.sum_ite]
      have h3 : (∑ j : J, if pair (d j) ≠ none then 1 else 0) = z := by
        simp [S_pair, z, Finset.sum_ite]
      simp only [Finset.sum_add_distrib, h1, h2, h3] at hsum
      exact hsum
    have hk_le_A : k ≤ A.card := by omega
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq hk_le_A
    refine ⟨fun j => if j ∈ T then some i₀ else none, ?_, ?_, ?_⟩
    · intro j i hq
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte, Option.some.injEq] at hq
        have hmem := hTA hj
        simp only [A, mem_filter, mem_univ, true_and] at hmem
        subst hq
        exact hmem
      · simp [hj] at hq
    · have hpt : ∀ j : J,
          (if pair (d j) = none then (if (if j ∈ T then some i₀ else none) = none then 8 else 16)
            else 10) =
          (if pair (d j) = none then 8 else 10) + (if j ∈ T then 8 else 0) := by
        intro j
        by_cases hj : j ∈ T
        · have hmem := hTA hj
          simp only [A, mem_filter, mem_univ, true_and] at hmem
          simp [hj, hmem.1]
        · simp [hj]
      have hunit :
          (∑ j : J, if pair (d j) = none then
              (if (if j ∈ T then some i₀ else none) = none then 8 else 16) else 10) =
            72 * k + 2 * z + 8 * k := by
        calc
          _ = ∑ j : J, ((if pair (d j) = none then 8 else 10) + (if j ∈ T then 8 else 0)) :=
            Finset.sum_congr rfl fun j _ => hpt j
          _ = (∑ j : J, if pair (d j) = none then 8 else 10) +
              (∑ j : J, if j ∈ T then 8 else 0) := Finset.sum_add_distrib
          _ = 72 * k + 2 * z + 8 * k := by
            rw [hunit_base]
            have hT : (∑ j : J, if j ∈ T then 8 else 0) = 8 * k := by
              simp [Finset.sum_ite, hTcard, mul_comm]
            rw [hT]
      dsimp only
      omega
    · intro i
      by_cases hi : i = i₀
      · subst hi
        have hpt : ∀ j : J,
            (((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
              (if (if j ∈ T then some i else none) = none then 0 else 8) -
              (if (if j ∈ T then some i else none) = some i then 16 else 0)) +
              (if j ∈ T then 8 else 0)) =
            (if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) := by
          intro j
          by_cases hj : j ∈ T
          · have hmem := hTA hj
            simp only [A, mem_filter, mem_univ, true_and] at hmem
            simp [hj, hmem.1, hmem.2]
          · simp [hj]
        have hsum :
            (∑ j : J, ((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
              (if (if j ∈ T then some i else none) = none then 0 else 8) -
              (if (if j ∈ T then some i else none) = some i then 16 else 0))) + 8 * k =
            (∑ j : J, if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) := by
          have hT : (∑ j : J, if j ∈ T then 8 else 0) = 8 * k := by
            simp [Finset.sum_ite, hTcard, mul_comm]
          rw [← hT, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hpt j
        have hhb := hheavy_base i
        dsimp only
        omega
      · have hpt : ∀ j : J,
            ((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
              (if (if j ∈ T then some i₀ else none) = none then 0 else 8) -
              (if (if j ∈ T then some i₀ else none) = some i then 16 else 0)) =
            (if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
              (if j ∈ T then 8 else 0) := by
          intro j
          by_cases hj : j ∈ T
          · have hne : i₀ ≠ i := Ne.symm hi
            simp [hj, hne]
          · simp [hj]
        have hsum :
            (∑ j : J, ((if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) +
              (if (if j ∈ T then some i₀ else none) = none then 0 else 8) -
              (if (if j ∈ T then some i₀ else none) = some i then 16 else 0))) =
            (∑ j : J, if pair (d j) = none then (if d j i = 2 then 0 else 8) else 6) + 8 * k := by
          have hT : (∑ j : J, if j ∈ T then 8 else 0) = 8 * k := by
            simp [Finset.sum_ite, hTcard, mul_comm]
          rw [← hT, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hpt j
        have hhb := hheavy_base i
        have hpb := hpair_b i₀ i hi
        dsimp only
        omega
  · push_neg at hlow
    refine ⟨fun _ => none, ?_, ?_, ?_⟩
    · intro j i hq
      simp at hq
    · simp only [↓reduceIte]
      omega
    · intro i
      have hhb := hheavy_base i
      have hge := hlow i
      simp only [↓reduceIte, add_zero, reduceCtorEq, Nat.sub_zero]
      omega

#print axioms corrections

end Hexagon
