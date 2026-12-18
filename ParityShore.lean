import RobustTripleCuts

/-!
# Zero-cost connectivity in a shore

A cut and a nonnegative integer edge price share one budget.
Below four units, edges of price zero connect each shore.
The same budget gives a toughness bound after vertex deletion.
-/

namespace FractionalCuts.TripleWeights

open Finset
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- The incident triple mass equals the internal mass plus the mass across the cut. -/
theorem incident_mass_exact (hu : TripleWeights U) (A : Finset V) :
    incidentMass U A = tripleMass U A + 3 * cutWeight (used U) A := by
  have hpoint (a b c : V) :
      (if a ∈ A ∨ b ∈ A ∨ c ∈ A then (1 : ℝ) else 0) =
        (if a ∈ A ∧ b ∈ A ∧ c ∈ A then 1 else 0) +
          (CutObjectives.delta A a b + CutObjectives.delta A a c +
            CutObjectives.delta A b c) / 2 := by
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
      simp [ha, hb, hc, CutObjectives.delta]
  have hinternal : (∑ a, ∑ b, ∑ c,
      (if a ∈ A ∧ b ∈ A ∧ c ∈ A then 1 else 0) * U a b c) =
      tripleMass U A := by
    unfold tripleMass
    simp only [ite_mul, one_mul, zero_mul, ite_and, sum_ite_irrel,
      sum_const_zero, sum_ite_mem, univ_inter]
  have hedges := hu.triangle_payment (CutObjectives.delta A)
  rw [CutObjectives.objective_delta hu.symmetric] at hedges
  have hform : incidentMass U A = ∑ a, ∑ b, ∑ c,
      (if a ∈ A ∨ b ∈ A ∨ c ∈ A then (1 : ℝ) else 0) * U a b c := by
    unfold incidentMass
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    by_cases h : a ∈ A ∨ b ∈ A ∨ c ∈ A <;> simp [h]
  rw [hform]
  simp_rw [hpoint]
  simp only [add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div]
  have hedges' :
      (∑ a, ∑ b, ∑ c, CutObjectives.delta A a b * U a b c) +
          (∑ a, ∑ b, ∑ c, CutObjectives.delta A a c * U a b c) +
          (∑ a, ∑ b, ∑ c, CutObjectives.delta A b c * U a b c) =
        6 * cutWeight (used U) A := by
    rw [← hedges]
    simp only [add_mul, sum_add_distrib]
  rw [hinternal, hedges']
  ring

/-- Sparsity gives a sharp upper bound for the incident triple mass. -/
theorem incident_mass_upper_strong (hu : TripleWeights U) (A : Finset V)
    (hcard : 2 ≤ A.card) (hproper : A ≠ univ) :
    incidentMass U A ≤
      2 * (A.card : ℝ) - 4 + 3 * cutWeight (used U) A := by
  rw [incident_mass_exact hu A]
  linarith [hu.sparse A hcard hproper]

private theorem shore_two_labels_card {J : Type} [Fintype J] [DecidableEq J] (i j : J) :
    (univ.filter fun x => i = x ∨ j = x).card ≤ 2 := by
  calc
    _ ≤ ({i, j} : Finset J).card := card_le_card (by intro x hx; simp_all [eq_comm])
    _ ≤ 2 := Finset.card_le_two

private theorem shore_two_labels_repeat_card {J : Type} [Fintype J] [DecidableEq J]
    (i j : J) :
    (univ.filter fun x => i = x ∨ j = x ∨ i = x).card ≤ 2 := by
  calc
    _ ≤ ({i, j} : Finset J).card := card_le_card (by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rcases hx with h | h | h <;> simp [h, eq_comm])
    _ ≤ 2 := Finset.card_le_two

private theorem shore_three_labels_card {J : Type} [Fintype J] [DecidableEq J]
    (i j k : J) :
    (univ.filter fun x => i = x ∨ j = x ∨ k = x).card ≤ 3 := by
  calc
    _ ≤ ({i, j, k} : Finset J).card :=
      card_le_card (by intro x hx; simp_all [eq_comm])
    _ ≤ 3 := Finset.card_le_three

/-- Three labels touch at most one group plus their intergroup edge prices. -/
theorem touch_count_bound {J : Type} [Fintype J] [DecidableEq J]
    (dva dvb dab : ℝ) (hv ha hb : Option J)
    (hva : ∀ i j, hv = some i → ha = some j → i ≠ j → 1 ≤ dva)
    (hvb : ∀ i j, hv = some i → hb = some j → i ≠ j → 1 ≤ dvb)
    (hab : ∀ i j, ha = some i → hb = some j → i ≠ j → 1 ≤ dab)
    (hdva : 0 ≤ dva) (hdvb : 0 ≤ dvb) (hdab : 0 ≤ dab) :
    (∑ j, if hv = some j ∨ ha = some j ∨ hb = some j then (1 : ℝ) else 0) ≤
      1 + dva + dvb + dab := by
  cases hv with
  | none =>
      cases ha with
      | none =>
          cases hb with
          | none => simp; linarith
          | some k => simp; linarith
      | some i =>
          cases hb with
          | none => simp; linarith
          | some j =>
              by_cases hij : i = j
              · subst j; simp; linarith
              · have h := hab i j rfl rfl hij
                simp [hij]
                have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
                  exact_mod_cast shore_two_labels_card i j
                linarith
  | some i =>
      cases ha with
      | none =>
          cases hb with
          | none => simp; linarith
          | some j =>
              by_cases hij : i = j
              · subst j; simp; linarith
              · have h := hvb i j rfl rfl hij
                simp [hij]
                have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
                  exact_mod_cast shore_two_labels_card i j
                linarith
      | some j =>
          cases hb with
          | none =>
              by_cases hij : i = j
              · subst j; simp; linarith
              · have h := hva i j rfl rfl hij
                simp [hij]
                have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
                  exact_mod_cast shore_two_labels_card i j
                linarith
          | some k =>
              by_cases hij : i = j
              · subst j
                by_cases hik : i = k
                · subst k; simp; linarith
                · have h := hvb i k rfl rfl hik
                  simp [hik]
                  have hc : (((univ.filter fun x => i = x ∨ k = x).card : ℕ) : ℝ) ≤ 2 := by
                    exact_mod_cast shore_two_labels_card i k
                  linarith
              · by_cases hik : i = k
                · subst k
                  have h := hva i j rfl rfl hij
                  simp [hij]
                  have hc : (((univ.filter fun x => i = x ∨ j = x ∨ i = x).card : ℕ) : ℝ) ≤ 2 := by
                    exact_mod_cast shore_two_labels_repeat_card i j
                  linarith
                · by_cases hjk : j = k
                  · subst k
                    have h := hva i j rfl rfl hij
                    simp [hij]
                    have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
                      exact_mod_cast shore_two_labels_card i j
                    linarith
                  · have h1 := hva i j rfl rfl hij
                    have h2 := hvb i k rfl rfl hik
                    simp [hij, hik, hjk]
                    have hc : (((univ.filter fun x => i = x ∨ j = x ∨ k = x).card : ℕ) : ℝ) ≤ 3 := by
                      exact_mod_cast shore_three_labels_card i j k
                    linarith

private theorem incident_components_upper
    {J : Type} [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (A : Finset V) (f : V → V → ℕ)
    (P : J → Finset V)
    (hsub : ∀ j, P j ⊆ A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcost : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, 0 < f a b) :
    (∑ j, incidentMass U (P j)) ≤
      incidentMass U A + 6 * objective (fun a b => (f a b : ℝ)) (used U) := by
  let label (v : V) : Option J :=
    if h : ∃ j, v ∈ P j then some (Classical.choose h) else none
  have hlabel (v : V) (j : J) : v ∈ P j ↔ label v = some j := by
    unfold label
    split_ifs with h
    · let k := Classical.choose h
      have hk : v ∈ P k := Classical.choose_spec h
      constructor
      · intro hj
        have hkj : k = j := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hdisj k j hne)) hk hj
        dsimp only [k] at hkj
        simp [hkj]
      · intro he
        simpa using Option.some.inj he.symm ▸ hk
    · constructor
      · intro hj
        exact (h ⟨j, hj⟩).elim
      · simp
  have hupper : (∑ v, ∑ a, ∑ b, ∑ j,
      if v ∈ P j ∨ a ∈ P j ∨ b ∈ P j then U v a b else 0) ≤
      ∑ v, ∑ a, ∑ b,
        ((if v ∈ A ∨ a ∈ A ∨ b ∈ A then (1 : ℝ) else 0) +
          (f v a : ℝ) + f v b + f a b) * U v a b := by
    refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have hva : ∀ i j, label v = some i → label a = some j → i ≠ j →
        1 ≤ (f v a : ℝ) := by
      intro i j hvi haj hij
      exact_mod_cast Nat.succ_le_of_lt
        (hcost i j hij v ((hlabel v i).mpr hvi) a ((hlabel a j).mpr haj))
    have hvb : ∀ i j, label v = some i → label b = some j → i ≠ j →
        1 ≤ (f v b : ℝ) := by
      intro i j hvi hbj hij
      exact_mod_cast Nat.succ_le_of_lt
        (hcost i j hij v ((hlabel v i).mpr hvi) b ((hlabel b j).mpr hbj))
    have hab : ∀ i j, label a = some i → label b = some j → i ≠ j →
        1 ≤ (f a b : ℝ) := by
      intro i j hai hbj hij
      exact_mod_cast Nat.succ_le_of_lt
        (hcost i j hij a ((hlabel a i).mpr hai) b ((hlabel b j).mpr hbj))
    by_cases hnone : label v = none ∧ label a = none ∧ label b = none
    · have hz : ∀ j, ¬ (v ∈ P j ∨ a ∈ P j ∨ b ∈ P j) := by
        intro j h
        rcases h with h | h | h
        · have he := (hlabel v j).mp h
          rw [hnone.1] at he
          exact Option.noConfusion he
        · have he := (hlabel a j).mp h
          rw [hnone.2.1] at he
          exact Option.noConfusion he
        · have he := (hlabel b j).mp h
          rw [hnone.2.2] at he
          exact Option.noConfusion he
      simp [hz]
      exact mul_nonneg (by positivity) (hu.nonneg v a b)
    · have htouch : v ∈ A ∨ a ∈ A ∨ b ∈ A := by
        rcases not_and_or.mp hnone with hv | hab
        · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hv
          exact Or.inl (hsub j ((hlabel v j).mpr hj))
        · rcases not_and_or.mp hab with ha | hb
          · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp ha
            exact Or.inr (Or.inl (hsub j ((hlabel a j).mpr hj)))
          · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hb
            exact Or.inr (Or.inr (hsub j ((hlabel b j).mpr hj)))
      have hc := touch_count_bound (f v a) (f v b) (f a b)
        (label v) (label a) (label b) hva hvb hab
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hc' : (∑ j,
          if v ∈ P j ∨ a ∈ P j ∨ b ∈ P j then (1 : ℝ) else 0) ≤
          1 + (f v a : ℝ) + f v b + f a b := by
        simpa only [hlabel v, hlabel a, hlabel b] using hc
      simpa only [htouch, if_true, ite_mul, one_mul, zero_mul, sum_mul] using
        mul_le_mul_of_nonneg_right hc' (hu.nonneg v a b)
  have hrewrite : (∑ j, incidentMass U (P j)) =
      ∑ v, ∑ a, ∑ b, ∑ j,
        if v ∈ P j ∨ a ∈ P j ∨ b ∈ P j then U v a b else 0 := by
    unfold incidentMass
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
  rw [hrewrite]
  refine hupper.trans ?_
  have hper := hu.triangle_payment (fun a b => (f a b : ℝ))
  have heq : (∑ v, ∑ a, ∑ b,
      ((if v ∈ A ∨ a ∈ A ∨ b ∈ A then (1 : ℝ) else 0) +
        (f v a : ℝ) + f v b + f a b) * U v a b) =
      incidentMass U A +
        (∑ v, ∑ a, ∑ b,
          ((f v a : ℝ) + f v b + f a b) * U v a b) := by
    unfold incidentMass
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    ring
  rw [heq, hper]

/-- Two times the component count is at most the number of deleted vertices plus three. -/
theorem shore_component_bound
    {J : Type} [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (f : V → V → ℕ)
    (A S : Finset V) (hA : A.Nonempty) (hAp : A ≠ univ) (hSA : S ⊆ A)
    (hJ : 2 ≤ Fintype.card J) (P : J → Finset V)
    (hne : ∀ j, (P j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hparts : ∀ v, v ∈ A \ S ↔ ∃ j, v ∈ P j)
    (hcost : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, 0 < f a b)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun a b => (f a b : ℝ)) (used U) < 4) :
    2 * Fintype.card J ≤ S.card + 3 := by
  have hsub (j : J) : P j ⊆ A := by
    intro v hv
    exact (mem_sdiff.mp ((hparts v).mpr ⟨j, hv⟩)).1
  have hAcard : 2 ≤ A.card := by
    let j : J := Classical.choice (Fintype.card_pos_iff.mp (by omega))
    obtain ⟨k, hkj⟩ :=
      Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    obtain ⟨a, ha⟩ := hne j
    obtain ⟨b, hb⟩ := hne k
    have hab : a ≠ b := fun h =>
      (Finset.disjoint_left.mp (hdisj j k hkj.symm)) ha (h ▸ hb)
    have hpair : ({a, b} : Finset V).card = 2 := by simp [hab]
    rw [← hpair]
    apply card_le_card
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hsub j ha
    · exact hsub k hb
  have hcomp (j : J) : 2 ≤ (P j)ᶜ.card := by
    obtain ⟨k, hkj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    obtain ⟨v, hv⟩ := hne k
    have hvA : v ∈ A := hsub k hv
    have hvj : v ∉ P j := fun h =>
      (Finset.disjoint_left.mp (hdisj k j hkj)) hv h
    have hAc : Aᶜ.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he
      apply hAp
      rw [← compl_compl A, he, compl_empty])
    obtain ⟨w, hw⟩ := hAc
    have hwA : w ∉ A := mem_compl.mp hw
    have hwj : w ∉ P j := fun h => hwA (hsub j h)
    have hvw : v ≠ w := fun h => hwA (h ▸ hvA)
    have hcard : ({v, w} : Finset V).card = 2 := by simp [hvw]
    rw [← hcard]
    apply card_le_card
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_compl]
    rcases hx with rfl | rfl
    · exact hvj
    · exact hwj
  have hlower (j : J) :
      2 * (((P j).card : ℝ) + 2) ≤ incidentMass U (P j) :=
    incident_mass_lower hu (P j) (hne j) (hcomp j)
  have hlowerSum :
      (∑ j, 2 * (((P j).card : ℝ) + 2)) ≤
        ∑ j, incidentMass U (P j) :=
    sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hlower j
  have hupper := incident_components_upper hu A f P hsub hdisj hcost
  have hmass := incident_mass_upper_strong hu A hAcard hAp
  have hpair : ((univ : Finset J) : Set J).PairwiseDisjoint P := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hunion : univ.biUnion P = A \ S := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and]
    exact (hparts v).symm
  have hcards : ∑ j, (P j).card = (A \ S).card := by
    rw [← card_biUnion hpair, hunion]
  have hdiff : (A \ S).card = A.card - S.card := by
    rw [card_sdiff hSA]
  have hcut : 2 ≤ cutWeight (used U) A := hu.feasible.subtour A hA hAp
  have hreal :
      4 * (Fintype.card J : ℝ) - 2 * (S.card : ℝ) < 8 := by
    have hchain := hlowerSum.trans (hupper.trans (add_le_add_right hmass _))
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul] at hchain
    rw [← Nat.cast_sum, hcards, hdiff, Nat.cast_sub (card_le_card hSA)] at hchain
    have hb := hbudget
    linarith
  have hint : 2 * Fintype.card J < S.card + 4 := by
    exact_mod_cast (show (2 * Fintype.card J : ℝ) < S.card + 4 by linarith)
  omega

private theorem cut_union_disjoint {x : V → V → ℝ}
    (hx : SubtourFeasible x) (P Q : Finset V) (hd : Disjoint P Q) :
    cutWeight x P + cutWeight x Q =
      cutWeight x (P ∪ Q) + 2 * crossWeight x P Q := by
  have hinter : crossWeight x (P ∪ Q) (P ∪ Q) =
      crossWeight x P P + crossWeight x P Q +
        crossWeight x Q P + crossWeight x Q Q := by
    unfold crossWeight
    rw [sum_union hd]
    simp_rw [sum_union hd]
    simp only [sum_add_distrib]
    ring
  rw [cutWeight_eq_two_mul_card_sub hx.row_sum,
    cutWeight_eq_two_mul_card_sub hx.row_sum,
    cutWeight_eq_two_mul_card_sub hx.row_sum]
  rw [card_union_of_disjoint hd, hinter, crossWeight_symm hx.symm Q P]
  push_cast
  ring

private theorem cross_le_objective
    (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ a b, f a b = f b a) (P Q : Finset V)
    (hd : Disjoint P Q)
    (hcost : ∀ a ∈ P, ∀ b ∈ Q, 0 < f a b) :
    crossWeight (used U) P Q ≤
      objective (fun a b => (f a b : ℝ)) (used U) := by
  let g : V → V → ℝ := fun a b =>
    if (a ∈ P ∧ b ∈ Q) ∨ (a ∈ Q ∧ b ∈ P) then 1 else 0
  have hgf (a b : V) : g a b ≤ (f a b : ℝ) := by
    unfold g
    split_ifs with h
    · rcases h with h | h
      · exact_mod_cast Nat.succ_le_of_lt (hcost a h.1 b h.2)
      · rw [hfs]
        exact_mod_cast Nat.succ_le_of_lt (hcost b h.2 a h.1)
    · exact Nat.cast_nonneg _
  have hleft : (∑ a, ∑ b,
      if a ∈ P ∧ b ∈ Q then used U a b else 0) =
      crossWeight (used U) P Q := by
    unfold crossWeight
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hright : (∑ a, ∑ b,
      if a ∈ Q ∧ b ∈ P then used U a b else 0) =
      crossWeight (used U) P Q := by
    calc
      _ = crossWeight (used U) Q P := by
        unfold crossWeight
        simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
      _ = _ := crossWeight_symm hu.symmetric Q P
  have hg : objective g (used U) = crossWeight (used U) P Q := by
    unfold objective g
    have hsplit : (∑ a, ∑ b,
        (if (a ∈ P ∧ b ∈ Q) ∨ (a ∈ Q ∧ b ∈ P) then 1 else 0) *
          used U a b) =
        (∑ a, ∑ b, if a ∈ P ∧ b ∈ Q then used U a b else 0) +
        (∑ a, ∑ b, if a ∈ Q ∧ b ∈ P then used U a b else 0) := by
      simp only [ite_mul, one_mul, zero_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases hP : a ∈ P <;> by_cases hQ : a ∈ Q <;>
        by_cases hbP : b ∈ P <;> by_cases hbQ : b ∈ Q <;>
        simp [hP, hQ, hbP, hbQ]
      · exact (Finset.disjoint_left.mp hd hP hQ).elim
    rw [hsplit, hleft, hright]
    ring
  rw [← hg]
  exact HalfCuts.objective_mono hu.feasible hgf

/-- Each two-part partition of a shore has a zero-price edge across it. -/
theorem shore_zero_connected
    (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ a b, f a b = f b a)
    (A P Q : Finset V)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hd : Disjoint P Q)
    (hunion : P ∪ Q = A)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun a b => (f a b : ℝ)) (used U) < 4) :
    ∃ a ∈ P, ∃ b ∈ Q, f a b = 0 := by
  by_contra! hcost
  have hPp : P ≠ univ := by
    intro h
    obtain ⟨b, hb⟩ := hQ
    exact (Finset.disjoint_left.mp hd (h.symm ▸ mem_univ b) hb)
  have hQp : Q ≠ univ := by
    intro h
    obtain ⟨a, ha⟩ := hP
    exact (Finset.disjoint_left.mp hd ha (h.symm ▸ mem_univ a))
  have hcutP := hu.feasible.subtour P hP hPp
  have hcutQ := hu.feasible.subtour Q hQ hQp
  have hid := cut_union_disjoint hu.feasible P Q hd
  rw [hunion] at hid
  have hcross := cross_le_objective hu f hfs P Q hd
    (fun a ha b hb => Nat.pos_of_ne_zero (hcost a ha b hb))
  linarith

#print axioms shore_component_bound
#print axioms shore_zero_connected

end
end FractionalCuts.TripleWeights
