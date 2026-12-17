import CoverSquares

/-!
Positive semidefinite moments prove Boolean capacity and blossom inequalities.
-/

namespace BlossomSquares

open Finset

noncomputable section

variable {E J : Type*} [DecidableEq E]

/-- A null subset in each large set gives the integral count bound. -/
theorem count_le_of_null_subsets {k t : ℕ} {F : Finset E}
    {m : Finset E → ℝ} (h : Localizing.PSD t m)
    (hk : 1 ≤ k) (hd : k+1 ≤ 2*t)
    (hnull : ∀ B ∈ F.powersetCard (k+1),
      ∃ A ⊆ B, A.card ≤ t ∧ m A = 0) :
    (∑ e ∈ F, m {e}) ≤ (k : ℝ) * m ∅ := by
  have hp := MatchingFactorial.polynomial_nonneg h F
    (MatchingPolynomial.P_nonneg hk) (MatchingPolynomial.P_degree hd)
  have hzero (B : Finset E) (hB : B ∈ F.powersetCard (k+1)) : m B = 0 := by
    obtain ⟨A,hAB,hAcard,hA⟩ := hnull B hB
    apply h.zero_superset hAcard hA hAB
    rw [(mem_powersetCard.mp hB).2]
    exact hd
  have hins (ho : ¬ Odd k) (e : E) (he : e ∈ F)
      (B : Finset E) (hB : B ∈ F.powersetCard (k+1)) : m (insert e B) = 0 := by
    obtain ⟨A,hAB,hAcard,hA⟩ := hnull B hB
    apply h.zero_superset hAcard hA (hAB.trans (subset_insert e B))
    have hkEven := Nat.not_odd_iff_even.mp ho
    obtain ⟨r,hr⟩ := hkEven
    exact (card_insert_le e B).trans (by
      rw [(mem_powersetCard.mp hB).2]
      omega)
  have hbound := MatchingFactorial.bound_of_small_moments hp (hε := le_rfl)
    (fun B hB => by simp [hzero B hB])
    (fun ho e he B hB => by simp [hins ho e he B hB])
  simpa [MatchingFactorial.expectedCount,MatchingFactorial.errorPrice] using hbound

/-- One more element than a row capacity has zero joint moment. -/
theorem overfull_row_zero {t : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (R : J → Finset E) (b : J → ℕ)
    {j : J} (hrow : ∀ S, S ⊆ R j → S.card = b j →
      ∑ e ∈ R j, m (insert e S) = (b j : ℝ) * m S)
    (hdegree : b j + 1 ≤ t) {A : Finset E}
    (hAR : A ⊆ R j) (hAcard : A.card = b j + 1) :
    m A = 0 := by
  have hAne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he⟩ := hAne
  let S := A.erase e
  have heS : e ∉ S := not_mem_erase e A
  have hScard : S.card = b j := by
    dsimp only [S]
    rw [card_erase_of_mem he,hAcard]
    exact Nat.add_sub_cancel_right (b j) 1
  have hSR : S ⊆ R j := (erase_subset e A).trans hAR
  have hnonneg (f : E) : 0 ≤ m (insert f S) := by
    apply Localizing.psd_nonneg h
    exact (card_insert_le f S).trans (by omega)
  have hAS : insert e S = A := insert_erase he
  have hsubset : insert e S ⊆ R j := by simpa only [hAS] using hAR
  have hsum := sum_le_sum_of_subset_of_nonneg hsubset
    (fun f _ _ => hnonneg f)
  have hsumS : ∑ f ∈ S, m (insert f S) = (b j : ℝ) * m S := by
    calc
      _ = ∑ _f ∈ S, m S := sum_congr rfl fun f hf => by
        rw [insert_eq_of_mem hf]
      _ = (b j : ℝ) * m S := by simp [hScard]
  rw [sum_insert heS,hsumS,hrow S hSR hScard,hAS] at hsum
  have hA0 : 0 ≤ m A := by rw [← hAS]; exact hnonneg e
  linarith

variable [DecidableEq J] [Fintype E]

/-- Each internal edge has two endpoints in `W`. -/
def internalEdges (left right : E → J) (W : Finset J) : Finset E :=
  univ.filter fun e => left e ∈ W ∧ right e ∈ W

/-- Each crossing edge has one endpoint in `W` and one outside. -/
def crossingEdges (left right : E → J) (W : Finset J) : Finset E :=
  univ.filter fun e =>
    (left e ∈ W ∧ right e ∉ W) ∨ (left e ∉ W ∧ right e ∈ W)

/-- The selected edges that use one row. -/
def selectedAt (left right : E → J) (B : Finset E) (j : J) : Finset E :=
  B.filter fun e => left e = j ∨ right e = j

omit [DecidableEq E] [Fintype E] in
private theorem card_filter_eq_sum_ite (s : Finset E) (p : E → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ e ∈ s, if p e then 1 else 0 := by
  rw [card_eq_sum_ones,sum_filter]

/-- The sum by rows and the sum by edges give the same incidence count. -/
theorem incidence_sum (left right : E → J) (W : Finset J) (B : Finset E) :
    (∑ j ∈ W, (selectedAt left right B j).card) =
      ∑ e ∈ B,
        (CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e).card := by
  simp_rw [selectedAt,card_filter_eq_sum_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [CoverSquares.coveredRows,card_filter_eq_sum_ite]
  apply sum_congr rfl
  intro j _
  simp only [CoverSquares.incidentRow,mem_filter,mem_univ,true_and]

/-- An internal edge has two row incidences. -/
theorem coveredRows_internal_card (left right : E → J)
    (hend : ∀ e, left e ≠ right e) (W : Finset J) {e : E}
    (he : e ∈ internalEdges left right W) :
    (CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e).card = 2 := by
  have hi : left e ∈ W ∧ right e ∈ W := (mem_filter.mp he).2
  have hset : CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e =
      {left e,right e} := by
    ext j
    simp only [CoverSquares.coveredRows,mem_filter,CoverSquares.incidentRow,
      mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      exact h.imp Eq.symm Eq.symm
    · intro h
      rcases h with rfl | rfl
      · exact ⟨hi.1,Or.inl rfl⟩
      · exact ⟨hi.2,Or.inr rfl⟩
  rw [hset,card_pair (hend e)]

/-- A crossing edge has one row incidence. -/
theorem coveredRows_crossing_card (left right : E → J) (W : Finset J) {e : E}
    (he : e ∈ crossingEdges left right W) :
    (CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e).card = 1 := by
  rcases (mem_filter.mp he).2 with h | h
  · have hset : CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e =
        {left e} := by
      ext j
      simp only [CoverSquares.coveredRows,mem_filter,CoverSquares.incidentRow,
        mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨hj,hl | hr⟩
        · exact hl.symm
        · subst j
          exact (h.2 hj).elim
      · rintro rfl
        exact ⟨h.1,Or.inl rfl⟩
    simp [hset]
  · have hset : CoverSquares.coveredRows (CoverSquares.incidentRow left right) W e =
        {right e} := by
      ext j
      simp only [CoverSquares.coveredRows,mem_filter,CoverSquares.incidentRow,
        mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨hj,hl | hr⟩
        · subst j
          exact (h.1 hj).elim
        · exact hr.symm
      · rintro rfl
        exact ⟨h.2,Or.inr rfl⟩
    simp [hset]

/-- An odd blossom selection above its bound saturates one capacity row. -/
theorem exists_overfull_row (left right : E → J) (hend : ∀ e, left e ≠ right e)
    (W : Finset J) (b : J → ℕ) {F B : Finset E} {k : ℕ}
    (hF : F ⊆ crossingEdges left right W)
    (hodd : (∑ j ∈ W, b j) + F.card = 2*k+1)
    (hBG : B ⊆ internalEdges left right W ∪ F) (hBcard : B.card = k+1) :
    ∃ j ∈ W, b j < (selectedAt left right B j).card := by
  let R := CoverSquares.incidentRow left right
  let C := CoverSquares.coveredRows R W
  have hedge (e : E) (he : e ∈ B) : (C e).card + (if e ∈ F then 1 else 0) = 2 := by
    rcases mem_union.mp (hBG he) with hi | heF
    · have hcard : (C e).card = 2 := coveredRows_internal_card left right hend W hi
      have hnotF : e ∉ F := by
        intro heF'
        have hc := coveredRows_crossing_card left right W (hF heF')
        rw [hcard] at hc
        omega
      simp [hcard,hnotF]
    · have hcard : (C e).card = 1 := coveredRows_crossing_card left right W (hF heF)
      simp [hcard,heF]
  have htotal : (∑ e ∈ B, (C e).card) + (B.filter fun e => e ∈ F).card =
      2 * B.card := by
    rw [card_filter_eq_sum_ite,← sum_add_distrib]
    calc
      _ = ∑ _e ∈ B, 2 := sum_congr rfl fun e he => hedge e he
      _ = 2 * B.card := by simp [Nat.mul_comm]
  have hfilter : (B.filter fun e => e ∈ F).card ≤ F.card := by
    apply card_le_card
    intro e he
    exact (mem_filter.mp he).2
  have hinc : (∑ j ∈ W, b j) < ∑ e ∈ B, (C e).card := by
    omega
  rw [← incidence_sum left right W B] at hinc
  by_contra hn
  have hle : ∀ j ∈ W, (selectedAt left right B j).card ≤ b j := by
    intro j hj
    by_contra hnot
    exact hn ⟨j,hj,Nat.lt_of_not_ge hnot⟩
  have hsumle := sum_le_sum fun j hj => hle j hj
  omega

/-- The square system proves the full odd Boolean `b`-matching blossom inequality. -/
theorem blossom_count_le {t k : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hk : 1 ≤ k) (hd : k+1 ≤ 2*t)
    (left right : E → J) (hend : ∀ e, left e ≠ right e)
    (W : Finset J) (b : J → ℕ)
    (hdegree : ∀ j ∈ W, b j + 1 ≤ t)
    (hrow : ∀ j ∈ W, ∀ S, S ⊆ CoverSquares.incidentRow left right j →
      S.card = b j →
      ∑ e ∈ CoverSquares.incidentRow left right j, m (insert e S) =
        (b j : ℝ) * m S)
    {F : Finset E} (hF : F ⊆ crossingEdges left right W)
    (hodd : (∑ j ∈ W, b j) + F.card = 2*k+1) :
    (∑ e ∈ internalEdges left right W ∪ F, m {e}) ≤ (k : ℝ) * m ∅ := by
  apply count_le_of_null_subsets h hk hd
  intro B hB
  obtain ⟨hBG,hBcard⟩ := mem_powersetCard.mp hB
  obtain ⟨j,hj,hover⟩ := exists_overfull_row left right hend W b hF hodd hBG hBcard
  let S := selectedAt left right B j
  obtain ⟨A,hAS,hAcard⟩ := exists_subset_card_eq
    (show b j + 1 ≤ S.card by exact hover)
  have hAB : A ⊆ B := hAS.trans (filter_subset _ _)
  have hAR : A ⊆ CoverSquares.incidentRow left right j := by
    intro e he
    have heS := hAS he
    have hp := (mem_filter.mp heS).2
    simpa only [CoverSquares.incidentRow,mem_filter,mem_univ,true_and] using hp
  refine ⟨A,hAB,?_,?_⟩
  · rw [hAcard]
    exact hdegree j hj
  · exact overfull_row_zero h (CoverSquares.incidentRow left right) b
      (hrow j hj) (hdegree j hj) hAR hAcard

/-- The blossom bound equals the floor of the odd capacity expression. -/
theorem blossom_inequality {t k : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hk : 1 ≤ k) (hd : k+1 ≤ 2*t)
    (left right : E → J) (hend : ∀ e, left e ≠ right e)
    (W : Finset J) (b : J → ℕ)
    (hdegree : ∀ j ∈ W, b j + 1 ≤ t)
    (hrow : ∀ j ∈ W, ∀ S, S ⊆ CoverSquares.incidentRow left right j →
      S.card = b j →
      ∑ e ∈ CoverSquares.incidentRow left right j, m (insert e S) =
        (b j : ℝ) * m S)
    {F : Finset E} (hF : F ⊆ crossingEdges left right W)
    (hodd : (∑ j ∈ W, b j) + F.card = 2*k+1) :
    (∑ e ∈ internalEdges left right W ∪ F, m {e}) ≤
      ((((∑ j ∈ W, b j) + F.card) / 2 : ℕ) : ℝ) * m ∅ := by
  have hkdiv : ((∑ j ∈ W, b j) + F.card) / 2 = k := by
    rw [hodd]
    omega
  rw [hkdiv]
  exact blossom_count_le h hk hd left right hend W b hdegree hrow hF hodd

#print axioms count_le_of_null_subsets
#print axioms overfull_row_zero
#print axioms incidence_sum
#print axioms coveredRows_internal_card
#print axioms coveredRows_crossing_card
#print axioms exists_overfull_row
#print axioms blossom_count_le
#print axioms blossom_inequality

end


end BlossomSquares
