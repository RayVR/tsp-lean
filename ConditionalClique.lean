import OddConditioning

namespace ConditionalClique
open Finset OddConditioning

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- A vertex permutation that does not move `covered S` does not change the moment of an added pair. -/
theorem tightMoment_uncovered_perm (k : ℕ) (σ : Equiv.Perm I)
    (S : Finset (I × I)) (hfix : ∀ x ∈ covered S, σ x = x) (u v : I) :
    tightMoment k (insert (σ u, σ v) S) = tightMoment k (insert (u, v) S) := by
  have himg : S.image (σ.prodCongr σ) = S := by
    conv_rhs => rw [← image_id (s := S)]
    refine image_congr fun p hp => ?_
    rcases p with ⟨a, b⟩
    have ha : a ∈ covered S := mem_covered.mpr ⟨b, Or.inl hp⟩
    have hb : b ∈ covered S := mem_covered.mpr ⟨a, Or.inr hp⟩
    simp [Equiv.prodCongr, hfix a ha, hfix b hb]
  have hins : (insert (u, v) S).image (σ.prodCongr σ) = insert (σ u, σ v) S := by
    rw [image_insert, himg]
    rfl
  rw [← hins, tightMoment_perm]

omit [Fintype I] in
/-- Two pairs of different uncovered vertices give the same moment. -/
theorem tightMoment_uncovered_eq (k : ℕ) (S : Finset (I × I))
    {u₁ v₁ u₂ v₂ : I}
    (hu₁ : u₁ ∉ covered S) (hv₁ : v₁ ∉ covered S)
    (hu₂ : u₂ ∉ covered S) (hv₂ : v₂ ∉ covered S)
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    tightMoment k (insert (u₁, v₁) S) = tightMoment k (insert (u₂, v₂) S) := by
  have hsecond : ∀ {a b c : I}, a ∉ covered S → b ∉ covered S → c ∉ covered S →
      a ≠ b → a ≠ c → tightMoment k (insert (a, b) S) = tightMoment k (insert (a, c) S) := by
    intro a b c _ hb hc hab hac
    have hfix : ∀ x ∈ covered S, Equiv.swap b c x = x := by
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ hx)) (fun h => hc (h ▸ hx))
    have hperm := tightMoment_uncovered_perm k (Equiv.swap b c) S hfix a b
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left] at hperm
    exact hperm.symm
  by_cases hu : u₁ = u₂
  · subst hu
    exact hsecond hu₁ hv₁ hv₂ h₁ h₂
  · calc
      tightMoment k (insert (u₁, v₁) S)
          = tightMoment k (insert (u₁, u₂) S) := hsecond hu₁ hv₁ hu₂ h₁ hu
      _ = tightMoment k (insert (u₂, u₁) S) := tightMoment_swap k S u₁ u₂
      _ = tightMoment k (insert (u₂, v₂) S) := hsecond hu₂ hu₁ hv₂ (Ne.symm hu) h₂

/-- Each pair of different uncovered vertices has equal conditional weight. -/
theorem tightMoment_uncovered_cond {k : ℕ}
    (hcard : Fintype.card I = 2 * k + 1)
    {S : Finset (I × I)} (hS : S.card < k) (hpos : 0 < tightMoment k S)
    {u v : I} (hu : u ∉ covered S) (hv : v ∉ covered S) (huv : u ≠ v) :
    tightMoment k (insert (u, v) S) / tightMoment k S =
      1 / (((covered S)ᶜ.card - 1 : ℕ) : ℝ) := by
  let U : Finset I := (covered S)ᶜ
  have huU : u ∈ U := mem_compl.mpr hu
  have hcov : (covered S).card ≤ 2 * S.card := covered_card_le S
  have hUcard : U.card = Fintype.card I - (covered S).card := card_compl (covered S)
  have hUgt : 0 < U.card - 1 := by omega
  have hUpos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hUgt
  have hrow : ∑ w : I, tightMoment k (insert (u, w) S) = tightMoment k S :=
    tightMoment_row hcard S hS u
  have hsplit : ∑ w : I, tightMoment k (insert (u, w) S) =
      ∑ w ∈ U.erase u, tightMoment k (insert (u, v) S) := by
    rw [← sum_subset (subset_univ (U.erase u))]
    · refine sum_congr rfl fun w hw => ?_
      have hwu : w ≠ u := (mem_erase.mp hw).1
      have hw_uncov : w ∉ covered S := mem_compl.mp (mem_erase.mp hw).2
      exact tightMoment_uncovered_eq k S hu hw_uncov hu hv (Ne.symm hwu) huv
    · intro w _ hw
      by_cases hwu : w = u
      · subst hwu
        exact tightMoment_loop k S w
      · have hw_cov : w ∈ covered S := by
          by_contra hnot
          exact hw (mem_erase.mpr ⟨hwu, mem_compl.mpr hnot⟩)
        exact tightMoment_invalid _ _ (not_isMatching_insert_free_covered hu hw_cov)
  rw [hsplit, sum_const, card_erase_of_mem huU, nsmul_eq_mul] at hrow
  have hden : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hUpos
  have hmne : tightMoment k S ≠ 0 := ne_of_gt hpos
  rw [div_eq_div_iff hmne hden, one_mul, mul_comm, hrow]

omit [Fintype I] [DecidableEq I] in
/-- Each finite set has a Boolean value on a minimum of half of its elements. -/
theorem exists_majority_bool (U : Finset I) (f : I → Bool) :
    ∃ b : Bool, (U.filter fun i => f i ≠ b).card ≤ (U.filter fun i => f i = b).card := by
  by_cases h : (U.filter fun i => f i = false).card ≤ (U.filter fun i => f i = true).card
  · refine ⟨true, ?_⟩
    simpa [Bool.not_eq_true] using h
  · refine ⟨false, ?_⟩
    have h' : (U.filter fun i => f i = true).card ≤ (U.filter fun i => f i = false).card :=
      le_of_not_ge h
    simpa [Bool.not_eq_false] using h'

/-- After conditioning on `S`, the minority side is not more than `2 * S.card` plus the cut weight. -/
theorem majority {k : ℕ} (hcard : Fintype.card I = 2*k+1)
    (S : Finset (I × I)) (hS : S.card < k) (hpos : 0 < tightMoment k S)
    (f : I → Bool) :
    ∃ b : Bool,
      (((univ.filter fun i => f i ≠ b).card : ℕ) : ℝ) ≤
        2 * (S.card : ℝ) +
        ∑ i : I, ∑ j ∈ univ.filter (fun j => f i ≠ f j),
          (tightMoment k (insert (i,j) S) / tightMoment k S) := by
  let U : Finset I := (covered S)ᶜ
  obtain ⟨b, hb⟩ := exists_majority_bool U f
  refine ⟨b, ?_⟩
  let A : Finset I := U.filter fun i => f i ≠ b
  let B : Finset I := U.filter fun i => f i = b
  let w : I → I → ℝ := fun i j => tightMoment k (insert (i, j) S) / tightMoment k S
  have hw_nonneg : ∀ i j : I, 0 ≤ w i j := fun i j =>
    div_nonneg (tightMoment_nonneg k _) (le_of_lt hpos)
  have hcov : (covered S).card ≤ 2 * S.card := covered_card_le S
  have hUcard : U.card = Fintype.card I - (covered S).card := card_compl (covered S)
  have hABsum : B.card + A.card = U.card :=
    filter_card_add_filter_neg_card_eq_card (s := U) (p := fun i => f i = b)
  have hb' : A.card ≤ B.card := hb
  have hUgt : 0 < U.card - 1 := by omega
  have hUpos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hUgt
  have h2B : U.card - 1 ≤ 2 * B.card := by omega
  have hvert_sub : univ.filter (fun i => f i ≠ b) ⊆ covered S ∪ A := by
    intro i hi
    have hne : f i ≠ b := (mem_filter.mp hi).2
    by_cases hic : i ∈ covered S
    · exact mem_union_left _ hic
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hic, hne⟩)
  have hvert_card : (univ.filter fun i => f i ≠ b).card ≤ 2 * S.card + A.card := by
    have h1 : (univ.filter fun i => f i ≠ b).card ≤ (covered S ∪ A).card :=
      card_le_card hvert_sub
    have h2 : (covered S ∪ A).card ≤ (covered S).card + A.card := card_union_le _ _
    omega
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr fun i hiA hiB => ?_
    exact (mem_filter.mp hiA).2 (mem_filter.mp hiB).2
  have hAB_val : ∑ i ∈ A, ∑ j ∈ B, w i j =
      (A.card : ℝ) * ((B.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) := by
    have hinner : ∀ i ∈ A, ∑ j ∈ B, w i j =
        (B.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ)) := by
      intro i hiA
      have hiU : i ∉ covered S := mem_compl.mp (mem_filter.mp hiA).1
      have hfi : f i ≠ b := (mem_filter.mp hiA).2
      have hcongr : ∑ j ∈ B, w i j = ∑ _j ∈ B, (1 / ((U.card - 1 : ℕ) : ℝ)) := by
        refine sum_congr rfl fun j hjB => ?_
        have hjU : j ∉ covered S := mem_compl.mp (mem_filter.mp hjB).1
        have hfj : f j = b := (mem_filter.mp hjB).2
        have hij : i ≠ j := fun h => hfi (h ▸ hfj)
        exact tightMoment_uncovered_cond hcard hS hpos hiU hjU hij
      rw [hcongr, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  have hBA_val : ∑ i ∈ B, ∑ j ∈ A, w i j =
      (B.card : ℝ) * ((A.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) := by
    have hinner : ∀ i ∈ B, ∑ j ∈ A, w i j =
        (A.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ)) := by
      intro i hiB
      have hiU : i ∉ covered S := mem_compl.mp (mem_filter.mp hiB).1
      have hfi : f i = b := (mem_filter.mp hiB).2
      have hcongr : ∑ j ∈ A, w i j = ∑ _j ∈ A, (1 / ((U.card - 1 : ℕ) : ℝ)) := by
        refine sum_congr rfl fun j hjA => ?_
        have hjU : j ∉ covered S := mem_compl.mp (mem_filter.mp hjA).1
        have hfj : f j ≠ b := (mem_filter.mp hjA).2
        have hij : i ≠ j := fun h => hfj (h ▸ hfi)
        exact tightMoment_uncovered_cond hcard hS hpos hiU hjU hij
      rw [hcongr, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  have hA_le : ∑ i ∈ A, ∑ j ∈ B, w i j ≤
      ∑ i ∈ A, ∑ j ∈ univ.filter (fun j => f i ≠ f j), w i j := by
    refine sum_le_sum fun i hiA => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun j hjB => ?_) (fun j _ _ => hw_nonneg i j)
    refine mem_filter.mpr ⟨mem_univ j, ?_⟩
    rw [(mem_filter.mp hjB).2]
    exact (mem_filter.mp hiA).2
  have hB_le : ∑ i ∈ B, ∑ j ∈ A, w i j ≤
      ∑ i ∈ B, ∑ j ∈ univ.filter (fun j => f i ≠ f j), w i j := by
    refine sum_le_sum fun i hiB => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun j hjA => ?_) (fun j _ _ => hw_nonneg i j)
    refine mem_filter.mpr ⟨mem_univ j, ?_⟩
    rw [(mem_filter.mp hiB).2]
    exact Ne.symm (mem_filter.mp hjA).2
  have hcut_ge :
      (A.card : ℝ) * ((B.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) +
      (B.card : ℝ) * ((A.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) ≤
      ∑ i : I, ∑ j ∈ univ.filter (fun j => f i ≠ f j), w i j := by
    have hsub : ∑ i ∈ A ∪ B, ∑ j ∈ univ.filter (fun j => f i ≠ f j), w i j ≤
        ∑ i : I, ∑ j ∈ univ.filter (fun j => f i ≠ f j), w i j :=
      sum_le_univ_sum_of_nonneg fun i => sum_nonneg fun j _ => hw_nonneg i j
    rw [sum_union hdisj] at hsub
    linarith [hAB_val, hBA_val, hA_le, hB_le, hsub]
  have hratio : (A.card : ℝ) ≤
      (A.card : ℝ) * ((B.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) +
      (B.card : ℝ) * ((A.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) := by
    have h2B_real : ((U.card - 1 : ℕ) : ℝ) ≤ 2 * (B.card : ℝ) := by
      exact_mod_cast h2B
    have hge1 : (1 : ℝ) ≤ 2 * (B.card : ℝ) / ((U.card - 1 : ℕ) : ℝ) :=
      (one_le_div hUpos).mpr h2B_real
    have hmul : (A.card : ℝ) * 1 ≤ (A.card : ℝ) * (2 * (B.card : ℝ) / ((U.card - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg A.card)
    have hring :
        (A.card : ℝ) * ((B.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) +
        (B.card : ℝ) * ((A.card : ℝ) * (1 / ((U.card - 1 : ℕ) : ℝ))) =
        (A.card : ℝ) * (2 * (B.card : ℝ) / ((U.card - 1 : ℕ) : ℝ)) := by
      ring
    linarith
  have hvert_real : (((univ.filter fun i => f i ≠ b).card : ℕ) : ℝ) ≤
      2 * (S.card : ℝ) + (A.card : ℝ) := by
    exact_mod_cast hvert_card
  dsimp only [w] at hcut_ge
  linarith

#print axioms tightMoment_uncovered_cond
#print axioms majority

end ConditionalClique
