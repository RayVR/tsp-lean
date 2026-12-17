import PartitionCuts

/-!
Disjoint pieces limit the signed turn cost of one block.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem signTurn_compl (A : Finset V) (v a b : V) :
    signTurn Aᶜ v a b =
      (if v ∈ A ∧ a ∉ A ∧ b ∉ A then 1 else 0) -
        if v ∉ A ∧ a ∈ A ∧ b ∈ A then 1 else 0 := by
  by_cases hv : v ∈ A <;> by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    norm_num [signTurn, turn, atCenter, hv, ha, hb]

omit [Fintype V] in
private theorem member_sum (hs : Separated B) (v : V) :
    (∑ A ∈ B, if v ∈ A then (1 : ℝ) else 0) =
      if v ∈ covered B then 1 else 0 := by
  by_cases hv : v ∈ covered B
  · obtain ⟨A, hAB, hvA⟩ := mem_biUnion.mp hv
    change v ∈ A at hvA
    rw [sum_eq_single A]
    · simp [hv, hvA]
    · intro D hDB hDA
      have hvD : v ∉ D := by
        intro hvD
        exact (disjoint_left.mp (hs A hAB D hDB hDA.symm)) hvA hvD
      simp [hvD]
    · simp [hAB]
  · have hnone : ∀ A ∈ B, v ∉ A := by
      intro A hAB hvA
      exact hv (mem_biUnion.mpr ⟨A, hAB, hvA⟩)
    rw [if_neg hv]
    exact sum_eq_zero fun A hAB => by simp [hnone A hAB]

private theorem piece_sum_le_member (hs : Separated B) (v a b : V) :
    (∑ A ∈ B, signTurn Aᶜ v a b) ≤
      if v ∈ covered B then 1 else 0 := by
  calc
    (∑ A ∈ B, signTurn Aᶜ v a b) ≤
        ∑ A ∈ B, if v ∈ A then (1 : ℝ) else 0 := by
      refine sum_le_sum fun A hAB => ?_
      rw [signTurn_compl]
      by_cases hv : v ∈ A <;> by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
        norm_num [hv, ha, hb]
    _ = _ := member_sum hs v

omit [Fintype V] in
private theorem signTurn_symm (S : Finset V) (v a b : V) :
    signTurn S v a b = signTurn S v b a := by
  simp only [signTurn, turn_symm, atCenter, and_left_comm (a := a ∉ S),
    and_comm (a := a ∉ S)]

omit [Fintype V] in
private theorem signTurn_le_zero_of_mem (S : Finset V) (v a b : V) (hv : v ∈ S) :
    signTurn S v a b ≤ 0 := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [signTurn, turn, atCenter, hv, ha, hb]

omit [Fintype V] in
private theorem signTurn_le_one (S : Finset V) (v a b : V) :
    signTurn S v a b ≤ 1 := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [signTurn, turn, atCenter, hv, ha, hb]

/-- The signed turn cost of one block is at most its piece weight. -/
theorem blockTurn_le {B : Finset (Finset V)} {g w : ℝ}
    (hs : Separated B) (hg : 0 ≤ g) (hw : g ≤ w) (v a b : V) :
    blockTurn B g w v a b ≤ w := by
  have hw0 : 0 ≤ w := hg.trans hw
  have hp := piece_sum_le_member hs v a b
  unfold blockTurn
  rw [← mul_sum]
  by_cases hv : v ∈ covered B
  · have ho := signTurn_le_zero_of_mem (covered B) v a b hv
    simp [hv] at hp
    have hgo : g * signTurn (covered B) v a b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg ho
    have hwp : w * (∑ A ∈ B, signTurn Aᶜ v a b) ≤ w := by
      simpa using mul_le_mul_of_nonneg_left hp hw0
    linarith
  · have ho := signTurn_le_one (covered B) v a b
    simp [hv] at hp
    have hgo : g * signTurn (covered B) v a b ≤ g := by
      simpa using mul_le_mul_of_nonneg_left ho hg
    have hwp : w * (∑ A ∈ B, signTurn Aᶜ v a b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw0 hp
    linarith

private theorem piece_sum_nonpos_of_repeat_left
    (hs : Separated B) {P : Finset V} (hPB : P ∈ B)
    {v a b : V} (hvP : v ∈ P) (haP : a ∈ P) :
    (∑ A ∈ B, signTurn Aᶜ v a b) ≤ 0 := by
  refine sum_nonpos fun A hAB => ?_
  rw [signTurn_compl]
  have hpos : ¬(v ∈ A ∧ a ∉ A ∧ b ∉ A) := by
    rintro ⟨hvA, haA, _⟩
    have hAP : A = P := by
      by_contra hne
      exact (disjoint_left.mp (hs A hAB P hPB hne)) hvA hvP
    exact haA (hAP ▸ haP)
  rw [if_neg hpos]
  split <;> norm_num

private theorem piece_sum_le_member_sub_one
    (hs : Separated B) {P : Finset V} (hPB : P ∈ B)
    {v a b : V} (hvP : v ∉ P) (haP : a ∈ P) (hbP : b ∈ P) :
    (∑ A ∈ B, signTurn Aᶜ v a b) ≤
      (if v ∈ covered B then 1 else 0) - 1 := by
  calc
    (∑ A ∈ B, signTurn Aᶜ v a b) ≤
        ∑ A ∈ B,
          ((if v ∈ A then (1 : ℝ) else 0) - if A = P then 1 else 0) := by
      refine sum_le_sum fun A hAB => ?_
      rw [signTurn_compl]
      by_cases hAP : A = P
      · subst A
        simp [hvP, haP, hbP]
      · have haA : a ∉ A := by
          intro haA
          exact (disjoint_left.mp (hs A hAB P hPB hAP)) haA haP
        have hbA : b ∉ A := by
          intro hbA
          exact (disjoint_left.mp (hs A hAB P hPB hAP)) hbA hbP
        by_cases hvA : v ∈ A <;> simp [hAP, hvA, haA, hbA]
    _ = _ := by
      rw [sum_sub_distrib, member_sum hs]
      simp [hPB]

/-- `repeatsPiece` makes the signed block turn nonpositive. -/
theorem blockTurn_repeat {B : Finset (Finset V)} {g w : ℝ}
    (hs : Separated B) (hg : 0 ≤ g) (hw : g ≤ w) (v a b : V)
    (hr : repeatsPiece B v a b) : blockTurn B g w v a b ≤ 0 := by
  have hw0 : 0 ≤ w := hg.trans hw
  obtain ⟨P, hPB, hp⟩ := hr
  rcases hp with hp | hp | hp
  · have hpiece := piece_sum_nonpos_of_repeat_left (b := b) hs hPB hp.1 hp.2
    have hvC : v ∈ covered B := mem_biUnion.mpr ⟨P, hPB, hp.1⟩
    have houter := signTurn_le_zero_of_mem (covered B) v a b hvC
    unfold blockTurn
    rw [← mul_sum]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hg houter)
      (mul_nonpos_of_nonneg_of_nonpos hw0 hpiece)
  · have hpiece' := piece_sum_nonpos_of_repeat_left (a := b) (b := a)
      hs hPB hp.1 hp.2
    have hpiece : (∑ A ∈ B, signTurn Aᶜ v a b) ≤ 0 := by
      calc
        (∑ A ∈ B, signTurn Aᶜ v a b) =
            ∑ A ∈ B, signTurn Aᶜ v b a :=
          sum_congr rfl fun A _ => signTurn_symm Aᶜ v a b
        _ ≤ 0 := hpiece'
    have hvC : v ∈ covered B := mem_biUnion.mpr ⟨P, hPB, hp.1⟩
    have houter := signTurn_le_zero_of_mem (covered B) v a b hvC
    unfold blockTurn
    rw [← mul_sum]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hg houter)
      (mul_nonpos_of_nonneg_of_nonpos hw0 hpiece)
  · by_cases hvP : v ∈ P
    · have hpiece := piece_sum_nonpos_of_repeat_left (b := b) hs hPB hvP hp.1
      have hvC : v ∈ covered B := mem_biUnion.mpr ⟨P, hPB, hvP⟩
      have houter := signTurn_le_zero_of_mem (covered B) v a b hvC
      unfold blockTurn
      rw [← mul_sum]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hg houter)
        (mul_nonpos_of_nonneg_of_nonpos hw0 hpiece)
    · have hpiece := piece_sum_le_member_sub_one hs hPB hvP hp.1 hp.2
      by_cases hvC : v ∈ covered B
      · have houter := signTurn_le_zero_of_mem (covered B) v a b hvC
        simp [hvC] at hpiece
        unfold blockTurn
        rw [← mul_sum]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hg houter)
          (mul_nonpos_of_nonneg_of_nonpos hw0 hpiece)
      · have houter : signTurn (covered B) v a b = 1 := by
          have haC : a ∈ covered B := mem_biUnion.mpr ⟨P, hPB, hp.1⟩
          have hbC : b ∈ covered B := mem_biUnion.mpr ⟨P, hPB, hp.2⟩
          simp [signTurn, turn, atCenter, hvC, haC, hbC]
        simp [hvC] at hpiece
        unfold blockTurn
        rw [← mul_sum, houter]
        have hwp : w * (∑ A ∈ B, signTurn Aᶜ v a b) ≤ -w := by
          simpa using mul_le_mul_of_nonneg_left hpiece hw0
        linarith

private theorem piece_sum_eq_one
    (hs : Separated B) {v a b : V}
    (hv : v ∈ covered B) (ha : a ∉ covered B) (hb : b ∉ covered B) :
    (∑ A ∈ B, signTurn Aᶜ v a b) = 1 := by
  have heq : ∀ A ∈ B, signTurn Aᶜ v a b = if v ∈ A then 1 else 0 := by
    intro A hAB
    have haA : a ∉ A := fun haA => ha (mem_biUnion.mpr ⟨A, hAB, haA⟩)
    have hbA : b ∉ A := fun hbA => hb (mem_biUnion.mpr ⟨A, hAB, hbA⟩)
    rw [signTurn_compl]
    by_cases hvA : v ∈ A <;> simp [hvA, haA, hbA]
  calc
    (∑ A ∈ B, signTurn Aᶜ v a b) =
        ∑ A ∈ B, if v ∈ A then (1 : ℝ) else 0 := sum_congr rfl heq
    _ = 1 := by rw [member_sum hs]; simp [hv]

private theorem piece_sum_eq_zero
    {v a b : V} (hv : v ∉ covered B)
    (hab : ¬(a ∈ covered B ∧ b ∈ covered B)) :
    (∑ A ∈ B, signTurn Aᶜ v a b) = 0 := by
  apply sum_eq_zero
  intro A hAB
  have hvA : v ∉ A := fun hvA => hv (mem_biUnion.mpr ⟨A, hAB, hvA⟩)
  have hnab : ¬(a ∈ A ∧ b ∈ A) := by
    rintro ⟨haA, hbA⟩
    exact hab ⟨mem_biUnion.mpr ⟨A, hAB, haA⟩,
      mem_biUnion.mpr ⟨A, hAB, hbA⟩⟩
  rw [signTurn_compl]
  simp [hvA, hnab]

/-- `blockTurn_minor` gives the signed block turn when no majority exists. -/
theorem blockTurn_minor {B : Finset (Finset V)} (hs : Separated B) (g w : ℝ)
    (v a b : V) (hm : ¬ majority B v a b) :
    blockTurn B g w v a b = if v ∈ covered B then w - g else 0 := by
  by_cases hv : v ∈ covered B
  · have ha : a ∉ covered B := fun ha => hm (Or.inl ⟨hv, ha⟩)
    have hb : b ∉ covered B := fun hb => hm (Or.inr (Or.inl ⟨hv, hb⟩))
    have hpiece := piece_sum_eq_one hs hv ha hb
    have houter : signTurn (covered B) v a b = -1 := by
      norm_num [signTurn, turn, atCenter, hv, ha, hb]
    unfold blockTurn
    rw [← mul_sum, hpiece, houter]
    simp [hv]
    ring
  · have hab : ¬(a ∈ covered B ∧ b ∈ covered B) :=
      fun hab => hm (Or.inr (Or.inr hab))
    have hpiece := piece_sum_eq_zero hv hab
    have houter : signTurn (covered B) v a b = 0 := by
      by_cases ha : a ∈ covered B <;> by_cases hb : b ∈ covered B
      · exact (hab ⟨ha, hb⟩).elim
      · simp [signTurn, turn, atCenter, hv, ha, hb]
      · simp [signTurn, turn, atCenter, hv, ha, hb]
      · simp [signTurn, turn, atCenter, hv, ha, hb]
    unfold blockTurn
    rw [← mul_sum, hpiece, houter]
    simp [hv]

#print axioms blockTurn_le
#print axioms blockTurn_repeat
#print axioms blockTurn_minor

end

end FractionalCuts
