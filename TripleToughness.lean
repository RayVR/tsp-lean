import TripleStrength

/-!
# Support bounds for symmetric triple weights

A separator of the support has a minimum of two vertices for each component.
-/

namespace FractionalCuts.TripleWeights

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- Mass of triples with a nonempty intersection with the set. -/
def incidentMass (U : V → V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ v, ∑ a, ∑ b, if v ∈ S ∨ a ∈ S ∨ b ∈ S then U v a b else 0

theorem incident_mass_eq (hu : TripleWeights U) (S : Finset V) :
    incidentMass U S =
      2 * (Fintype.card V : ℝ) - tripleMass U Sᶜ := by
  have hpartition : incidentMass U S + tripleMass U Sᶜ =
      payment U (fun _ _ _ => 1) := by
    have htriple : tripleMass U Sᶜ =
        ∑ v, ∑ a, ∑ b, if v ∈ Sᶜ ∧ a ∈ Sᶜ ∧ b ∈ Sᶜ then U v a b else 0 := by
      simp only [tripleMass, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem,
        univ_inter]
    rw [htriple]
    unfold incidentMass payment
    simp only [one_mul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [hv, ha, hb]
  rw [HalfCuts.payment_one hu] at hpartition
  linarith

/-- A set meets sufficient triple mass if its complement contains two vertices. -/
theorem incident_mass_lower (hu : TripleWeights U) (S : Finset V)
    (hne : S.Nonempty) (hc : 2 ≤ Sᶜ.card) :
    2 * ((S.card : ℝ) + 2) ≤ incidentMass U S := by
  have hp : Sᶜ ≠ univ := by
    intro h
    have hz : S = ∅ := by rw [← compl_compl S, h, compl_univ]
    exact hne.ne_empty hz
  have hs := hu.sparse Sᶜ hc hp
  have hcard : ((S.card : ℝ) + (Sᶜ.card : ℝ)) = Fintype.card V := by
    exact_mod_cast card_add_card_compl S
  rw [incident_mass_eq hu S]
  linarith

omit [DecidableEq V] in
private theorem entry_le_used (hu : TripleWeights U) (v a b x y : V)
    (hx : x = v ∨ x = a ∨ x = b) (hy : y = v ∨ y = a ∨ y = b) (hxy : x ≠ y) :
    U v a b ≤ used U x y := by
  have hva : U v a b ≤ used U v a := by
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg v a z) (mem_univ b)
  have hvb : U v a b ≤ used U v b := by
    rw [hu.arms v a b]
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg v b z) (mem_univ a)
  have hab : U v a b ≤ used U a b := by
    rw [hu.centers v a b, hu.arms a v b]
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg a b z) (mem_univ v)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals try { exact (hxy rfl).elim }
  · exact hva
  · exact hvb
  · simpa only [hu.symmetric] using hva
  · exact hab
  · simpa only [hu.symmetric] using hvb
  · simpa only [hu.symmetric] using hab

private theorem complement_card_two {J : Type} [Fintype J] (hu : TripleWeights U)
    (hJ : 2 ≤ Fintype.card J) (A : J → Finset V)
    (hne : ∀ j, (A j).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hz : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, used U a b = 0)
    (i : J) : 2 ≤ (A i)ᶜ.card := by
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) i
  obtain ⟨v, hv⟩ := hne j
  have hvi : v ∉ A i := fun hmem => (Finset.disjoint_left.mp (hd j i hji)) hv hmem
  have hpos : 0 < (A i)ᶜ.card := card_pos.mpr ⟨v, mem_compl.mpr hvi⟩
  by_contra hlt
  have hlt' : (A i)ᶜ.card < 2 := Nat.lt_of_not_ge hlt
  have hone : (A i)ᶜ.card = 1 := by omega
  obtain ⟨w, hw⟩ := card_eq_one.mp hone
  have hvw : v = w := by
    have : v ∈ ({w} : Finset V) := hw ▸ mem_compl.mpr hvi
    simpa using this
  have hcomp : (A i)ᶜ = {v} := by simpa [hvw] using hw
  have hrow : ∑ a, used U v a = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases hav : a = v
    · subst a
      exact hu.diagonal v
    · have hai : a ∈ A i := by
        by_contra hai
        have : a ∈ (A i)ᶜ := mem_compl.mpr hai
        rw [hcomp, mem_singleton] at this
        exact hav this
      exact hz j i hji v hv a hai
  rw [hu.degree v] at hrow
  norm_num at hrow

private theorem incident_sum_le {J : Type} [Fintype J] (hu : TripleWeights U)
    (A : J → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hz : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, used U a b = 0) :
    (∑ j, incidentMass U (A j)) ≤ incidentMass U (univ.biUnion A) := by
  unfold incidentMass
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases hnone : ∀ j, ¬ (v ∈ A j ∨ a ∈ A j ∨ b ∈ A j)
  · simp only [if_neg (hnone _),sum_const_zero]
    split
    · exact hu.nonneg v a b
    exact le_rfl
  push_neg at hnone
  obtain ⟨j, hj⟩ := hnone
  rw [sum_eq_single j]
  · have hh : v ∈ univ.biUnion A ∨ a ∈ univ.biUnion A ∨ b ∈ univ.biUnion A :=
      hj.imp (fun hx => subset_biUnion_of_mem A (mem_univ j) hx)
        (Or.imp (fun hx => subset_biUnion_of_mem A (mem_univ j) hx)
          (fun hx => subset_biUnion_of_mem A (mem_univ j) hx))
    rw [if_pos hj,if_pos hh]
  · intro k _ hkj
    by_cases hk : v ∈ A k ∨ a ∈ A k ∨ b ∈ A k
    · have hzero : U v a b = 0 := by
        obtain ⟨x, hx, hxj⟩ : ∃ x, (x = v ∨ x = a ∨ x = b) ∧ x ∈ A j := by
          rcases hj with hv | ha | hb
          · exact ⟨v, Or.inl rfl, hv⟩
          · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
          · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
        obtain ⟨y, hy, hyk⟩ : ∃ y, (y = v ∨ y = a ∨ y = b) ∧ y ∈ A k := by
          rcases hk with hv | ha | hb
          · exact ⟨v, Or.inl rfl, hv⟩
          · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
          · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
        have hxy : x ≠ y := fun h =>
          (Finset.disjoint_left.mp (hd j k hkj.symm)) hxj (h ▸ hyk)
        have hle := entry_le_used hu v a b x y hx hy hxy
        have he := hz j k hkj.symm x hxj y hyk
        linarith [hu.nonneg v a b]
      simpa [hk] using hzero
    · simp [hk]
  · simp

/-- The separator pays for its internal triples and two vertices for each group. -/
theorem support_mass_bound {J : Type} [Fintype J] (hu : TripleWeights U)
    (hJ : 2 ≤ Fintype.card J) (A : J → Finset V)
    (hne : ∀ j, (A j).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hz : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, used U a b = 0) :
    ((2 * Fintype.card J + ∑ j, (A j).card : ℕ) : ℝ) +
      tripleMass U (univ.biUnion A)ᶜ / 2 ≤ Fintype.card V := by
  classical
  have hlower (j : J) : 2 * (((A j).card : ℝ) + 2) ≤ incidentMass U (A j) :=
    incident_mass_lower hu (A j) (hne j) (complement_card_two hu hJ A hne hd hz j)
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hlower j
  have hupper := incident_sum_le hu A hd hz
  have hbound := hsum.trans hupper
  have hexpand : (∑ j, 2 * (((A j).card : ℝ) + 2)) =
      2 * (∑ j, ((A j).card : ℝ)) + 4 * Fintype.card J := by
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hexpand,incident_mass_eq hu] at hbound
  push_cast
  linarith

/-- The separator needs two vertices for each component. -/
theorem support_bound {J : Type} [Fintype J] (hu : TripleWeights U)
    (hJ : 2 ≤ Fintype.card J) (A : J → Finset V)
    (hne : ∀ j, (A j).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hz : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, used U a b = 0) :
    2 * Fintype.card J + ∑ j, (A j).card ≤ Fintype.card V := by
  have h := support_mass_bound hu hJ A hne hd hz
  have hn : 0 ≤ tripleMass U (univ.biUnion A)ᶜ := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => sum_nonneg fun k _ => hu.nonneg i j k
  exact_mod_cast (le_trans (le_add_of_nonneg_right (div_nonneg hn (by norm_num))) h)

#print axioms incident_mass_lower
#print axioms incident_mass_eq
#print axioms support_mass_bound
#print axioms support_bound

end

end FractionalCuts.TripleWeights
