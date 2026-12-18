import TripleToughness
import CutObjectives
import TripleAverage

/-!
# Robust support bounds for triple projections

A triple that meets two different shores contains an edge with positive cost.
-/

namespace FractionalCuts.TripleWeights
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private theorem two_labels_card {J : Type} [Fintype J] [DecidableEq J] (i j : J) :
    (univ.filter fun x => i = x ∨ j = x).card ≤ 2 := by
  calc
    _ ≤ ({i, j} : Finset J).card := card_le_card (by intro x hx; simp_all [eq_comm])
    _ ≤ 2 := Finset.card_le_two

private theorem two_labels_repeat_card {J : Type} [Fintype J] [DecidableEq J] (i j : J) :
    (univ.filter fun x => i = x ∨ j = x ∨ i = x).card ≤ 2 := by
  calc
    _ ≤ ({i, j} : Finset J).card := card_le_card (by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rcases hx with h | h | h <;> simp [h, eq_comm])
    _ ≤ 2 := Finset.card_le_two

private theorem three_labels_card {J : Type} [Fintype J] [DecidableEq J] (i j k : J) :
    (univ.filter fun x => i = x ∨ j = x ∨ k = x).card ≤ 3 := by
  calc
    _ ≤ ({i, j, k} : Finset J).card := card_le_card (by intro x hx; simp_all [eq_comm])
    _ ≤ 3 := Finset.card_le_three

omit [Fintype V] in
private theorem Bool.touch_count {J : Type} [Fintype J] [DecidableEq J]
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
        · subst j
          simp
          linarith
        · have h := hab i j rfl rfl hij
          simp [hij]
          have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
            exact_mod_cast two_labels_card i j
          linarith
  | some i =>
    cases ha with
    | none =>
      cases hb with
      | none => simp; linarith
      | some j =>
        by_cases hij : i = j
        · subst j
          simp
          linarith
        · have h := hvb i j rfl rfl hij
          simp [hij]
          have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
            exact_mod_cast two_labels_card i j
          linarith
    | some j =>
      cases hb with
      | none =>
        by_cases hij : i = j
        · subst j
          simp
          linarith
        · have h := hva i j rfl rfl hij
          simp [hij]
          have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
            exact_mod_cast two_labels_card i j
          linarith
      | some k =>
        by_cases hij : i = j
        · subst j
          by_cases hik : i = k
          · subst k
            simp
            linarith
          · have h := hvb i k rfl rfl hik
            simp [hik]
            have hc : (((univ.filter fun x => i = x ∨ k = x).card : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast two_labels_card i k
            linarith
        · by_cases hik : i = k
          · subst k
            have h := hva i j rfl rfl hij
            simp [hij]
            have hc : (((univ.filter fun x => i = x ∨ j = x ∨ i = x).card : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast two_labels_repeat_card i j
            linarith
          · by_cases hjk : j = k
            · subst k
              have h := hva i j rfl rfl hij
              simp [hij]
              have hc : (((univ.filter fun x => i = x ∨ j = x).card : ℕ) : ℝ) ≤ 2 := by
                exact_mod_cast two_labels_card i j
              linarith
            · have h1 := hva i j rfl rfl hij
              have h2 := hvb i k rfl rfl hik
              simp [hij, hik, hjk]
              have hc : (((univ.filter fun x => i = x ∨ j = x ∨ k = x).card : ℕ) : ℝ) ≤ 3 := by
                exact_mod_cast three_labels_card i j k
              linarith

private theorem incident_sum_le_cost {J : Type} [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (d : V → V → ℝ)
    (hdn : ∀ u v, 0 ≤ d u v)
    (A : J → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcost : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ d a b) :
    (∑ j, incidentMass U (A j)) ≤
      2 * (Fintype.card V : ℝ) + 6 * objective d (used U) := by
  classical
  let label (v : V) : Option J :=
    if h : ∃ j, v ∈ A j then some (Classical.choose h) else none
  have hlabel (v : V) (j : J) : v ∈ A j ↔ label v = some j := by
    unfold label
    split_ifs with h
    · let k := Classical.choose h
      have hk : v ∈ A k := Classical.choose_spec h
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
      if v ∈ A j ∨ a ∈ A j ∨ b ∈ A j then U v a b else 0) ≤
      ∑ v, ∑ a, ∑ b, (1 + d v a + d v b + d a b) * U v a b := by
    refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have hva : ∀ i j, label v = some i → label a = some j → i ≠ j → 1 ≤ d v a := by
      intro i j hvi haj hij
      exact hcost i j hij v ((hlabel v i).mpr hvi) a ((hlabel a j).mpr haj)
    have hvb : ∀ i j, label v = some i → label b = some j → i ≠ j → 1 ≤ d v b := by
      intro i j hvi hbj hij
      exact hcost i j hij v ((hlabel v i).mpr hvi) b ((hlabel b j).mpr hbj)
    have hab : ∀ i j, label a = some i → label b = some j → i ≠ j → 1 ≤ d a b := by
      intro i j hai hbj hij
      exact hcost i j hij a ((hlabel a i).mpr hai) b ((hlabel b j).mpr hbj)
    have hc := Bool.touch_count (d v a) (d v b) (d a b)
      (label v) (label a) (label b) hva hvb hab (hdn v a) (hdn v b) (hdn a b)
    have hc' : (∑ j, if v ∈ A j ∨ a ∈ A j ∨ b ∈ A j then (1 : ℝ) else 0) ≤
        1 + d v a + d v b + d a b := by
      simpa only [hlabel v, hlabel a, hlabel b] using hc
    simpa only [ite_mul, one_mul, zero_mul, sum_mul] using
      mul_le_mul_of_nonneg_right hc' (hu.nonneg v a b)
  have hrewrite : (∑ j, incidentMass U (A j)) =
      ∑ v, ∑ a, ∑ b, ∑ j,
        if v ∈ A j ∨ a ∈ A j ∨ b ∈ A j then U v a b else 0 := by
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
  have hone := HalfCuts.payment_one hu
  have hper := hu.triangle_payment d
  change payment U (fun a b c => d a b + d a c + d b c) =
    6 * objective d (used U) at hper
  have heq : (∑ v, ∑ a, ∑ b, (1 + d v a + d v b + d a b) * U v a b) =
      payment U (fun _ _ _ => 1) +
        payment U (fun v a b => d v a + d v b + d a b) := by
    unfold payment
    simp only [add_mul, one_mul, sum_add_distrib]
    ring
  rw [heq, hone]
  linarith

private theorem disjoint_card_sum_le {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Finset V) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (∑ j, (A j).card) ≤ Fintype.card V := by
  have hp : ((univ : Finset J) : Set J).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hc := Finset.card_biUnion hp
  rw [← hc]
  exact card_le_card (by intro v _; simp)

/-- Three times the edge cost bounds the deficit in the number of vertices. -/
theorem robust_support_bound {J : Type} [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (hJ : 2 ≤ Fintype.card J)
    (d : V → V → ℝ) (hdn : ∀ u v, 0 ≤ d u v)
    (hds : ∀ u v, d u v = d v u)
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcost : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ d a b) :
    2 * (Fintype.card J : ℝ) + ∑ j, ((A j).card : ℝ) ≤
      Fintype.card V + 3 * objective d (used U) := by
  classical
  by_cases hall : ∀ j, 2 ≤ (A j)ᶜ.card
  · have hlower (j : J) : 2 * (((A j).card : ℝ) + 2) ≤ incidentMass U (A j) :=
      incident_mass_lower hu (A j) (hne j) (hall j)
    have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hlower j
    have hupper := incident_sum_le_cost hu d hdn A hdisj hcost
    have hbound := hsum.trans hupper
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul] at hbound
    linarith
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) i
    obtain ⟨v, hvj⟩ := hne j
    have hvi : v ∉ A i := fun h => (Finset.disjoint_left.mp (hdisj j i hji)) hvj h
    have hvcomp : v ∈ (A i)ᶜ := mem_compl.mpr hvi
    have hcompcard : (A i)ᶜ.card = 1 := by
      have hp : 0 < (A i)ᶜ.card := card_pos.mpr ⟨v, hvcomp⟩
      omega
    have hcomp : (A i)ᶜ = {v} := by
      obtain ⟨w, hw⟩ := card_eq_one.mp hcompcard
      have hvw : v = w := by
        have : v ∈ ({w} : Finset V) := hw ▸ hvcomp
        simpa using this
      simpa [hvw] using hw
    have hcover (k : J) : k = i ∨ k = j := by
      by_cases hki : k = i
      · exact Or.inl hki
      · right
        obtain ⟨w, hwk⟩ := hne k
        have hwi : w ∉ A i := fun h =>
          (Finset.disjoint_left.mp (hdisj k i hki)) hwk h
        have hwv : w = v := by
          have : w ∈ ({v} : Finset V) := hcomp ▸ mem_compl.mpr hwi
          simpa using this
        by_cases hkj : k = j
        · exact hkj
        · exfalso
          exact (Finset.disjoint_left.mp (hdisj k j hkj)) hwk (hwv ▸ hvj)
    have hJle : Fintype.card J ≤ 2 := by
      have hsub : (univ : Finset J) ⊆ {i, j} := by
        intro k _
        simp [hcover k]
      exact (card_le_card hsub).trans Finset.card_le_two
    have hJeq : Fintype.card J = 2 := by omega
    have hsumcard : (∑ k, (A k).card) ≤ Fintype.card V :=
      disjoint_card_sum_le A hdisj
    have hdelta : ∀ a b, delta ({v} : Finset V) a b ≤ d a b := by
      intro a b
      by_cases ha : a = v <;> by_cases hb : b = v
      · subst a; subst b
        simp [delta, hdn]
      · subst a
        have hbi' : b ∈ A i := by
          by_cases hbi : b ∈ A i
          · exact hbi
          · exfalso
            have : b ∈ ({v} : Finset V) := hcomp ▸ mem_compl.mpr hbi
            simp at this
            exact hb this
        have hc := hcost j i hji v hvj b hbi'
        simp [delta, hb]
        exact hc
      · subst b
        have hai' : a ∈ A i := by
          by_cases hai : a ∈ A i
          · exact hai
          · exfalso
            have : a ∈ ({v} : Finset V) := hcomp ▸ mem_compl.mpr hai
            simp at this
            exact ha this
        have hc := hcost j i hji v hvj a hai'
        rw [hds a v]
        simpa [delta, ha] using hc
      · simp [delta, ha, hb, hdn]
    have hobj : 2 ≤ objective d (used U) := by
      calc
        2 = cutWeight (used U) ({v} : Finset V) := by
          simpa [FractionalCuts.degree] using (hu.feasible.degree_two v).symm
        _ = objective (delta ({v} : Finset V)) (used U) :=
          (objective_delta hu.symmetric _).symm
        _ ≤ objective d (used U) := HalfCuts.objective_mono hu.feasible hdelta
    have hsumreal : (∑ k, ((A k).card : ℝ)) ≤ Fintype.card V := by
      exact_mod_cast hsumcard
    rw [hJeq]
    norm_num
    linarith

/-- A cost below one leaves two other vertices for each group after the first. -/
theorem robust_support_bound_lt_one {J : Type} [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (hJ : 2 ≤ Fintype.card J)
    (d : V → V → ℝ) (hdn : ∀ u v, 0 ≤ d u v)
    (hds : ∀ u v, d u v = d v u)
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcost : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ d a b)
    (hlt : objective d (used U) < 1) :
    2 * (Fintype.card J - 1) ≤ Fintype.card V - ∑ j, (A j).card := by
  have hmain := robust_support_bound hu hJ d hdn hds A hne hdisj hcost
  have hreal : (2 * Fintype.card J + ∑ j, (A j).card : ℕ) <
      (Fintype.card V : ℝ) + 3 := by
    push_cast
    linarith
  have hnat : 2 * Fintype.card J + ∑ j, (A j).card < Fintype.card V + 3 := by
    exact_mod_cast hreal
  omega

#print axioms robust_support_bound
#print axioms robust_support_bound_lt_one
end
end FractionalCuts.TripleWeights
