import QuartetRobust
import QuartetDistance
import DefectPacking

namespace TourDecomposition.Quartet
open Finset TreeBalance LocalObstructions FindDefect
open TourDecomposition.DefectPacking

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- An adaptive budget `k` gives a fixed robust budget of at most `5 * k`. -/
theorem robustExceptions_card_le_five_mul (q : V → V → ℚ)
    (hq : ∀ i j, q i j = q j i) (ε : ℚ) (hε : 0 ≤ ε) (r : V) (k : ℕ)
    (hadaptive : ∀ c : V → V → ℚ, (∀ i j, c i j = c j i) →
      Within q c univ ε → (exceptions c).card ≤ k) :
    (robustExceptions q ε).card ≤ 5 * k := by
  classical
  let g := fun S : Finset V => Good q S ∧ QuartetMargin q S ε
  let F := badSets g
  let P := packing F
  let U := packingUnion F
  have hwitness : ∀ Q ∈ P, ∃ c : V → V → ℚ,
      (∀ i j, c i j = c j i) ∧ Within q c Q ε ∧ ¬ Good c Q := by
    intro Q hQP
    have hQF : Q ∈ F := packing_subset F hQP
    have hbad : ¬ g Q := (mem_badSets Q).mp hQF |>.2.2
    have hfixed : ¬ ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
        ∀ c : V → V → ℚ, (∀ i j, c i j = c j i) → Within q c Q ε →
          ∀ A ∈ t.sides, StrictOn c Q A := by
      intro h
      exact hbad ((uniform_tree_iff_good_quartetMargin q hq Q ε hε r).mp h)
    have hall : ¬ ∀ c : V → V → ℚ, (∀ i j, c i j = c j i) →
        Within q c Q ε → HasStrictTree c Q := by
      intro h
      exact hfixed ((perturbation_trees_iff_uniform (S := Q) hq hε).mp h)
    push_neg at hall
    obtain ⟨c,hcs,hcw,hntree⟩ := hall
    refine ⟨c,hcs,hcw,?_⟩
    intro hgood
    exact hntree ⟨tree c Q r,hgood.tree_spec hcs r⟩
  let patch : Finset V → V → V → ℚ := fun Q =>
    if hQ : Q ∈ P then (hwitness Q hQ).choose else q
  have patch_symm (Q : Finset V) (hQ : Q ∈ P) : ∀ i j, patch Q i j = patch Q j i := by
    unfold patch
    rw [dif_pos hQ]
    exact (hwitness Q hQ).choose_spec.1
  have patch_within (Q : Finset V) (hQ : Q ∈ P) : Within q (patch Q) Q ε := by
    unfold patch
    rw [dif_pos hQ]
    exact (hwitness Q hQ).choose_spec.2.1
  have patch_bad (Q : Finset V) (hQ : Q ∈ P) : ¬ Good (patch Q) Q := by
    unfold patch
    rw [dif_pos hQ]
    exact (hwitness Q hQ).choose_spec.2.2
  let c : V → V → ℚ := fun i j => q i j +
    ∑ Q ∈ P, if i ∈ Q ∧ j ∈ Q then patch Q i j - q i j else 0
  have sum_eq {Q : Finset V} (hQ : Q ∈ P) {i j : V} (hi : i ∈ Q) (hj : j ∈ Q) :
      (∑ R ∈ P, if i ∈ R ∧ j ∈ R then patch R i j - q i j else 0) =
        patch Q i j - q i j := by
    rw [sum_eq_single Q]
    · simp [hQ,hi,hj]
    · intro R hR hRQ
      have hdisj := packing_pairwise F hQ hR hRQ.symm
      have hnot : ¬ (i ∈ R ∧ j ∈ R) := fun h =>
        Finset.disjoint_left.mp hdisj hi h.1
      simp [hnot]
    · exact fun h => False.elim (h hQ)
  have c_eq_local {Q : Finset V} (hQ : Q ∈ P) {i j : V} (hi : i ∈ Q) (hj : j ∈ Q) :
      c i j = patch Q i j := by
    unfold c
    rw [sum_eq hQ hi hj]
    ring
  have hcSymm : ∀ i j, c i j = c j i := by
    intro i j
    unfold c
    rw [hq i j]
    congr 1
    apply sum_congr rfl
    intro Q hQ
    by_cases hi : i ∈ Q <;> by_cases hj : j ∈ Q
    · simp [hi,hj,patch_symm Q hQ i j]
    · simp [hi,hj]
    · simp [hi,hj]
    · simp [hi,hj]
  have hcWithin : Within q c univ ε := by
    intro i _ j _ hij
    by_cases hsame : ∃ Q ∈ P, i ∈ Q ∧ j ∈ Q
    · obtain ⟨Q,hQ,hi,hj⟩ := hsame
      rw [c_eq_local hQ hi hj]
      exact patch_within Q hQ i hi j hj hij
    · have hzero : (∑ Q ∈ P,
          if i ∈ Q ∧ j ∈ Q then patch Q i j - q i j else 0) = 0 := by
        apply sum_eq_zero
        intro Q hQ
        simp only [ite_eq_right_iff]
        exact fun h => False.elim (hsame ⟨Q,hQ,h⟩)
      unfold c
      rw [hzero]
      simp [hε]
  have hbadP : ∀ Q ∈ P, ¬ Good c Q := by
    intro Q hQ
    apply (good_congr (q := c) (q' := patch Q) fun i hi j hj => c_eq_local hQ hi hj).not.mpr
    exact patch_bad Q hQ
  have hexcGood := (exceptions_spec c).1
  have hexcHits : Hits (exceptions c) P := by
    intro Q hQ
    by_contra hdisj
    push_neg at hdisj
    have hsubset : Q ⊆ (exceptions c)ᶜ := by
      intro v hv
      exact mem_compl.mpr (hdisj v hv)
    exact hbadP Q hQ (hexcGood.subset hsubset)
  have hPcard : P.card ≤ k :=
    (pairwise_card_le_of_hits (packing_pairwise F) hexcHits).trans
      (hadaptive c hcSymm hcWithin)
  have hUgood : g Uᶜ := by
    apply (hits_badSets_iff ⟨good_empty q,by simp [QuartetMargin]⟩ (margin_local q ε) U).mp
    exact packingUnion_hits fun _ hA => badSets_nonempty hA
  have hrobust : (robustExceptions q ε).card ≤ U.card := (robust_spec q ε).2 U hUgood
  have hUcard : U.card ≤ 5 * P.card :=
    packingUnion_card_le fun _ hA => badSets_card_le_five hA
  exact hrobust.trans (hUcard.trans (Nat.mul_le_mul_left 5 hPcard))

#print axioms robustExceptions_card_le_five_mul

end TourDecomposition.Quartet
