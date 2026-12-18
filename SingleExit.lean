import TripleFactors
import SupportClosure

/-!
# Single-exit groups

Each group has at most one external vertex with a zero-cost edge.
The minimum incident cost is `4/3` for a singleton and `5/3` for a larger group.
-/

namespace FractionalCuts

open Finset HalfCuts

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

private def exitCharge (H : I → Finset V) (v : I → V) (i : I)
    (a b : V) : ℝ :=
  if (a ∈ H i ∧ b ∈ (insert (v i) (H i))ᶜ) ∨
      (b ∈ H i ∧ a ∈ (insert (v i) (H i))ᶜ) then 1 else 0

omit [DecidableEq I] in
private theorem objective_exitCharge
    {x : V → V → ℝ} (hs : ∀ a b, x a b = x b a)
    (H : I → Finset V) (v : I → V) :
    objective (fun a b ↦ ∑ i, exitCharge H v i a b) x =
      ∑ i, crossWeight x (H i) (insert (v i) (H i))ᶜ := by
  rw [CutObjectives.objective_sum]
  apply sum_congr rfl
  intro i _
  unfold objective exitCharge crossWeight
  have hleft :
      (∑ a, ∑ b,
        (if a ∈ H i ∧ b ∈ (insert (v i) (H i))ᶜ then x a b else 0)) =
        ∑ a ∈ H i, ∑ b ∈ (insert (v i) (H i))ᶜ, x a b := by
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hright :
      (∑ a, ∑ b,
        (if b ∈ H i ∧ a ∈ (insert (v i) (H i))ᶜ then x a b else 0)) =
        ∑ a ∈ H i, ∑ b ∈ (insert (v i) (H i))ᶜ, x a b := by
    calc
      _ = ∑ a ∈ (insert (v i) (H i))ᶜ, ∑ b ∈ H i, x a b := by
        simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
      _ = _ := crossWeight_symm hs _ _
  have hsplit :
      (∑ a, ∑ b,
        (if (a ∈ H i ∧ b ∈ (insert (v i) (H i))ᶜ) ∨
            (b ∈ H i ∧ a ∈ (insert (v i) (H i))ᶜ) then 1 else 0) * x a b) =
        (∑ a, ∑ b,
          if a ∈ H i ∧ b ∈ (insert (v i) (H i))ᶜ then x a b else 0) +
        (∑ a, ∑ b,
          if b ∈ H i ∧ a ∈ (insert (v i) (H i))ᶜ then x a b else 0) := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases ha : a ∈ H i <;>
      by_cases hb : b ∈ H i <;>
      by_cases hac : a ∈ (insert (v i) (H i))ᶜ <;>
      by_cases hbc : b ∈ (insert (v i) (H i))ᶜ <;>
      simp [ha, hb, hac, hbc]
  rw [hsplit, hleft, hright]
  ring

private theorem exitCharge_le
    (f : V → V → ℕ) (H : I → Finset V) (v : I → V)
    (hfs : ∀ a b, f a b = f b a)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (hexit : ∀ i, ∀ a ∈ H i, ∀ b ∉ H i, b ≠ v i → 0 < f a b)
    (a b : V) :
    (∑ i, exitCharge H v i a b) ≤ 2 * (f a b : ℝ) := by
  let A : Finset I := univ.filter fun i ↦ a ∈ H i
  let B : Finset I := univ.filter fun i ↦ b ∈ H i
  let C : Finset I := univ.filter fun i ↦
    (a ∈ H i ∧ b ∈ (insert (v i) (H i))ᶜ) ∨
      (b ∈ H i ∧ a ∈ (insert (v i) (H i))ᶜ)
  have hA : A.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    simp only [A, mem_filter, mem_univ, true_and] at hi hj
    by_contra hij
    exact (Finset.disjoint_left.mp (hdisj i j hij) hi hj)
  have hB : B.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    simp only [B, mem_filter, mem_univ, true_and] at hi hj
    by_contra hij
    exact (Finset.disjoint_left.mp (hdisj i j hij) hi hj)
  have hCA : C ⊆ A ∪ B := by
    intro i hi
    simp only [C, mem_filter, mem_univ, true_and] at hi
    rcases hi with hi | hi
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hi.1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi.1⟩)
  have hC : C.card ≤ 2 :=
    (card_le_card hCA).trans ((card_union_le A B).trans (by omega))
  have hsum : (∑ i, exitCharge H v i a b) = (C.card : ℝ) := by
    simp only [exitCharge, ← sum_boole, C]
  rw [hsum]
  by_cases hC0 : C = ∅
  · simp [hC0]
  have hpos : 0 < f a b := by
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hC0
    simp only [C, mem_filter, mem_univ, true_and] at hi
    rcases hi with hi | hi
    · have hc := mem_compl.mp hi.2
      exact hexit i a hi.1 b (fun hb ↦ hc (mem_insert_of_mem hb))
        (fun hb ↦ hc (mem_insert.mpr (Or.inl hb)))
    · have hc := mem_compl.mp hi.2
      rw [hfs]
      exact hexit i b hi.1 a (fun ha ↦ hc (mem_insert_of_mem ha))
        (fun ha ↦ hc (mem_insert.mpr (Or.inl ha)))
  exact_mod_cast (show C.card ≤ 2 * f a b by omega)

private theorem singleton_exit_lower
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V) (H : Finset V) (v : V)
    (hv : v ∉ H) (hcard : H.card = 1) :
    4 / 3 ≤ crossWeight (used U) H (insert v H)ᶜ := by
  obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
  have hav : a ≠ v := by simpa [eq_comm] using hv
  have hrow := hu.feasible.row_sum a
  have hedge := hu.edge_bound hn a v
  simp only [crossWeight, sum_singleton]
  have hsplit := sum_add_sum_compl (insert v {a}) (used U a)
  have hins : ∑ w ∈ insert v {a}, used U a w = used U a v := by
    simp [hav, hav.symm, hu.diagonal]
  rw [hins, hrow] at hsplit
  linarith

private theorem larger_exit_lower
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (H : Finset V) (v : V) (hv : v ∉ H)
    (hcard : 2 ≤ H.card) (hcomp : 3 ≤ Hᶜ.card) :
    5 / 3 ≤ crossWeight (used U) H (insert v H)ᶜ := by
  have hH := hu.cut_slack H ⟨hcard, by omega⟩
  have hinsCard : 2 ≤ (insert v H).card := by
    rw [card_insert_of_not_mem hv]
    omega
  have hcompCard : 2 ≤ (insert v H)ᶜ.card := by
    rw [compl_insert, card_erase_of_mem]
    · omega
    · simpa using hv
  have hins := hu.cut_slack (insert v H) ⟨hinsCard, hcompCard⟩
  have hpos := posimodularity hu.symmetric H (insert v H)
  have hdegree := hu.feasible.degree_two v
  change cutWeight (used U) {v} = 2 at hdegree
  have hdiff1 : H \ insert v H = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (subset_insert v H)
  have hdiff2 : insert v H \ H = {v} := by ext; simp [hv]
  have hinter : H ∩ insert v H = H := inter_eq_left.mpr (subset_insert v H)
  have hunion : H ∪ insert v H = insert v H := union_eq_right.mpr (subset_insert v H)
  have hempty : cutWeight (used U) ∅ = 0 := by simp [cutWeight, crossWeight]
  unfold slack at hH hins
  rw [hdiff1, hdiff2, hinter, hunion, hempty, hdegree] at hpos
  linarith

/-- The incident costs for disjoint groups count each edge at most two times. -/
theorem single_exit_price
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ a b, f a b = f b a)
    (H : I → Finset V) (v : I → V)
    (hne : ∀ i, (H i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (hcomp : ∀ i, 3 ≤ (H i)ᶜ.card)
    (hv : ∀ i, v i ∉ H i)
    (hexit : ∀ i, ∀ a ∈ H i, ∀ b ∉ H i, b ≠ v i → 0 < f a b) :
    4 * ((univ.filter fun i ↦ (H i).card = 1).card : ℝ) +
        5 * ((univ.filter fun i ↦ 2 ≤ (H i).card).card : ℝ) ≤
      6 * objective (fun a b ↦ (f a b : ℝ)) (used U) := by
  let S : Finset I := univ.filter fun i ↦ (H i).card = 1
  let L : Finset I := univ.filter fun i ↦ 2 ≤ (H i).card
  have hlower (i : I) :
      (if (H i).card = 1 then (4 / 3 : ℝ) else 5 / 3) ≤
        crossWeight (used U) (H i) (insert (v i) (H i))ᶜ := by
    by_cases hi : (H i).card = 1
    · simpa [hi] using singleton_exit_lower hu hn (H i) (v i) (hv i) hi
    · have hi2 : 2 ≤ (H i).card := by
        have := (hne i).card_pos
        omega
      simpa [hi] using larger_exit_lower hu (H i) (v i) (hv i) hi2 (hcomp i)
  have hlowSum := sum_le_sum fun i (_ : i ∈ univ) ↦ hlower i
  have hcost :
      (∑ i, crossWeight (used U) (H i) (insert (v i) (H i))ᶜ) ≤
        2 * objective (fun a b ↦ (f a b : ℝ)) (used U) := by
    rw [← objective_exitCharge hu.symmetric H v, ← CutObjectives.objective_mul]
    exact HalfCuts.objective_mono hu.feasible
      (fun a b ↦ exitCharge_le f H v hfs hdisj hexit a b)
  have hpartition (i : I) : (H i).card = 1 ∨ 2 ≤ (H i).card := by
    have := (hne i).card_pos
    omega
  have hsum :
      (∑ i, if (H i).card = 1 then (4 / 3 : ℝ) else 5 / 3) =
        (4 / 3 : ℝ) * S.card + (5 / 3 : ℝ) * L.card := by
    have hnot :
        univ.filter (fun i ↦ ¬ (H i).card = 1) = L := by
      ext i
      simp only [L, mem_filter, mem_univ, true_and]
      constructor
      · exact fun hi ↦ (hpartition i).resolve_left hi
      · exact fun hi heq ↦ by omega
    rw [Finset.sum_ite]
    simp only [sum_const, nsmul_eq_mul]
    rw [hnot]
    dsimp only [S, L]
    ring
  rw [hsum] at hlowSum
  dsimp only [S, L] at hlowSum ⊢
  linarith

/-- A cost below two permits at most two disjoint single-exit groups. -/
theorem single_exit_card
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ a b, f a b = f b a)
    (H : I → Finset V) (v : I → V)
    (hne : ∀ i, (H i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (hcomp : ∀ i, 3 ≤ (H i)ᶜ.card)
    (hv : ∀ i, v i ∉ H i)
    (hexit : ∀ i, ∀ a ∈ H i, ∀ b ∉ H i, b ≠ v i → 0 < f a b)
    (hbudget : objective (fun a b ↦ (f a b : ℝ)) (used U) < 2) :
    Fintype.card I ≤ 2 := by
  have hp := single_exit_price hu hn f hfs H v hne hdisj hcomp hv hexit
  have hsplit :
      Fintype.card I =
        (univ.filter fun i ↦ (H i).card = 1).card +
          (univ.filter fun i ↦ 2 ≤ (H i).card).card := by
    have hnot :
        univ.filter (fun i ↦ ¬ (H i).card = 1) =
          univ.filter (fun i ↦ 2 ≤ (H i).card) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have hi := (hne i).card_pos
      omega
    have hcard := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset I)) (fun i ↦ (H i).card = 1)
    rw [hnot] at hcard
    exact hcard.symm
  rw [hsplit]
  by_contra hle
  have hlarge : 3 ≤
      (univ.filter fun i ↦ (H i).card = 1).card +
        (univ.filter fun i ↦ 2 ≤ (H i).card).card := by omega
  have hreal :
      (12 : ℝ) ≤
        4 * ((univ.filter fun i ↦ (H i).card = 1).card : ℝ) +
          5 * ((univ.filter fun i ↦ 2 ≤ (H i).card).card : ℝ) := by
    exact_mod_cast (show
      12 ≤ 4 * (univ.filter fun i ↦ (H i).card = 1).card +
        5 * (univ.filter fun i ↦ 2 ≤ (H i).card).card by omega)
  linarith

#print axioms single_exit_price
#print axioms single_exit_card

end
end FractionalCuts
