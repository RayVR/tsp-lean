import PartitionCuts

/-!
# Price formula for separated blocks
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] in
private theorem other_piece_not_mem {B : Finset (Finset V)} (hs : Separated B)
    {A D : Finset V} (hA : A ∈ B) (hD : D ∈ B) (hAD : A ≠ D)
    {v : V} (hv : v ∈ A) : v ∉ D :=
  fun hvD ↦ disjoint_left.mp (hs A hA D hD hAD) hv hvD

private theorem piece_price_formula {B : Finset (Finset V)} (hs : Separated B)
    (w : ℝ) (a b : V) :
    (∑ A ∈ B, w * delta Aᶜ a b) =
      w * delta (covered B) a b + if apart B a b then 2 * w else 0 := by
  classical
  by_cases haC : a ∈ covered B
  · obtain ⟨A, hA, haA⟩ := mem_biUnion.mp haC
    change a ∈ A at haA
    by_cases hbC : b ∈ covered B
    · obtain ⟨D, hD, hbD⟩ := mem_biUnion.mp hbC
      change b ∈ D at hbD
      by_cases hAD : A = D
      · subst D
        have hnot : ¬ apart B a b := by
          intro h
          exact h.2.2 ⟨A, hA, haA, hbD⟩
        have hzero : (∑ Q ∈ B, w * delta Qᶜ a b) = 0 := by
          apply sum_eq_zero
          intro Q hQ
          by_cases hQA : Q = A
          · subst Q
            simp [delta, haA, hbD]
          · have haQ := other_piece_not_mem hs hA hQ (Ne.symm hQA) haA
            have hbQ := other_piece_not_mem hs hA hQ (Ne.symm hQA) hbD
            simp [delta, haQ, hbQ]
        rw [hzero]
        simp [delta, haC, hbC, hnot]
      · have hbA : b ∉ A := other_piece_not_mem hs hD hA (Ne.symm hAD) hbD
        have haD : a ∉ D := other_piece_not_mem hs hA hD hAD haA
        have hapart : apart B a b := by
          refine ⟨haC, hbC, ?_⟩
          rintro ⟨Q, hQ, haQ, hbQ⟩
          by_cases hQA : Q = A
          · subst Q
            exact hbA hbQ
          · exact other_piece_not_mem hs hA hQ (Ne.symm hQA) haA haQ
        have hsub : ({A, D} : Finset (Finset V)) ⊆ B := by
          rw [insert_subset_iff, singleton_subset_iff]
          exact ⟨hA, hD⟩
        have hsum : (∑ Q ∈ B, w * delta Qᶜ a b) =
            ∑ Q ∈ ({A, D} : Finset (Finset V)), w * delta Qᶜ a b := by
          symm
          apply sum_subset hsub
          intro Q hQ hQpair
          have hQA : Q ≠ A := by
            intro h
            subst Q
            exact hQpair (by simp)
          have hQD : Q ≠ D := by
            intro h
            subst Q
            exact hQpair (by simp)
          have haQ := other_piece_not_mem hs hA hQ (Ne.symm hQA) haA
          have hbQ := other_piece_not_mem hs hD hQ (Ne.symm hQD) hbD
          simp [delta, haQ, hbQ]
        rw [hsum]
        simp [delta, hAD, haA, hbA, haD, hbD, haC, hbC, hapart]
        ring
    · have hbQ : ∀ Q ∈ B, b ∉ Q := by
        intro Q hQ hb
        exact hbC (mem_biUnion.mpr ⟨Q, hQ, hb⟩)
      rw [sum_eq_single A]
      · have hbA := hbQ A hA
        simp [delta, haA, hbA, haC, hbC, apart]
      · intro Q hQ hQA
        have haQ := other_piece_not_mem hs hA hQ (Ne.symm hQA) haA
        simp [delta, haQ, hbQ Q hQ]
      · exact fun h ↦ (h hA).elim
  · have haQ : ∀ Q ∈ B, a ∉ Q := by
      intro Q hQ ha
      exact haC (mem_biUnion.mpr ⟨Q, hQ, ha⟩)
    by_cases hbC : b ∈ covered B
    · obtain ⟨D, hD, hbD⟩ := mem_biUnion.mp hbC
      change b ∈ D at hbD
      rw [sum_eq_single D]
      · have haD := haQ D hD
        simp [delta, haD, hbD, haC, hbC, apart]
      · intro Q hQ hQD
        have hbQ := other_piece_not_mem hs hD hQ (Ne.symm hQD) hbD
        simp [delta, haQ Q hQ, hbQ]
      · exact fun h ↦ (h hD).elim
    · have hbQ : ∀ Q ∈ B, b ∉ Q := by
        intro Q hQ hb
        exact hbC (mem_biUnion.mpr ⟨Q, hQ, hb⟩)
      have hzero : (∑ Q ∈ B, w * delta Qᶜ a b) = 0 := by
        apply sum_eq_zero
        intro Q hQ
        simp [delta, haQ Q hQ, hbQ Q hQ]
      rw [hzero]
      simp [delta, haC, hbC, apart]

/-- A separated block price is its outer cut plus two times the price between
different pieces. -/
theorem blockPrice_formula {B : Finset (Finset V)} (hs : Separated B)
    (g w : ℝ) (a b : V) :
    blockPrice B g w a b =
      (g + w) * delta (covered B) a b + (if apart B a b then 2 * w else 0) := by
  classical
  rw [blockPrice, piece_price_formula hs]
  ring

omit [Fintype V] in
/-- Only one of two disjoint blocks can contain a majority of one triple. -/
theorem disjoint_majority {B C : Finset (Finset V)} {v a b : V}
    (hd : Disjoint (covered B) (covered C))
    (hb : majority B v a b) (hc : majority C v a b) : False := by
  have hdis := disjoint_left.mp hd
  rcases hb with hva | hvb | hab <;> rcases hc with hva' | hvb' | hab'
  · exact hdis hva.1 hva'.1
  · exact hdis hva.1 hvb'.1
  · exact hdis hva.2 hab'.1
  · exact hdis hvb.1 hva'.1
  · exact hdis hvb.1 hvb'.1
  · exact hdis hvb.2 hab'.2
  · exact hdis hab.1 hva'.2
  · exact hdis hab.2 hvb'.2
  · exact hdis hab.1 hab'.1

#print axioms blockPrice_formula
#print axioms disjoint_majority

end

end FractionalCuts
