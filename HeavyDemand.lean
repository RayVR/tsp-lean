import HeavyContraction
import TripleCounts

/-!
# Integer demand after a heavy contraction

The contraction preserves a common triple denominator.
Its change in edge counts is an insertion demand for the deleted vertex.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The contracted tensor has the initial integer denominator. -/
theorem TripleWeights.heavy_counts {U : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ} (hu : TripleWeights U) (hq : 0 < q)
    (hm : ∀ i j k, 3 * (q : ℝ) * U i j k = m i j k)
    (hn : 5 ≤ Fintype.card V) {v a b : V}
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3) (hab : a ≠ b) :
    TripleCounts q (heavyReduced m v a b) := by
  have hr := (hu.heavy_contraction hn ha hb hab).1
  exact hr.counts hq (heavyReduced_scale hm v a b)

/-- The directed demand for insertion of the deleted vertex. -/
def heavyDemand (q : ℕ) (m : V → V → V → ℕ) (v a b : V) :
    Without v → Without v → ℕ := fun i j =>
  if i.1 = a ∧ j.1 = b then q
  else if i.1 = a ∧ j.1 ≠ a ∧ j.1 ≠ b then m v b j
  else if i.1 = b ∧ j.1 ≠ a ∧ j.1 ≠ b then m v a j
  else 0

/-- The new edge count equals the initial count plus the two directed demands. -/
theorem heavyReduced_edge_count {U : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ} (hu : TripleWeights U)
    (hm : ∀ i j k, 3 * (q : ℝ) * U i j k = m i j k)
    (hn : 5 ≤ Fintype.card V) {v a b : V}
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3) (hab : a ≠ b)
    (i j : Without v) :
    ∑ k, heavyReduced m v a b i j k =
      (∑ k, m i j k) + heavyDemand q m v a b i j + heavyDemand q m v a b j i := by
  have hva := hu.ne_of_heavy ha
  have hvb := hu.ne_of_heavy hb
  obtain ⟨hmass, hz⟩ := hu.heavy_pair (by omega) ha hb hab
  have hskip := hu.heavy_skip hn ha hb hab
  apply Nat.cast_injective (R := ℝ)
  rw [scaled_edge_count (heavyReduced_scale hm v a b), Nat.cast_add, Nat.cast_add, scaled_edge_count hm]
  by_cases hia : i.1 = a
  · have hi : i = (⟨a, hva.symm⟩ : Without v) := Subtype.ext hia
    subst i
    by_cases hja : j.1 = a
    · have hj : j = (⟨a, hva.symm⟩ : Without v) := Subtype.ext hja
      subst j
      simp [heavyDemand, hab, hu.diagonal,
        (hu.heavy_contraction hn ha hb hab).1.diagonal]
    by_cases hjb : j.1 = b
    · have hj : j = (⟨b, hvb.symm⟩ : Without v) := Subtype.ext hjb
      subst j
      rw [heavyReduced_ab hu hva hvb hab ha hb hmass, hskip]
      simp [heavyDemand, hab, hva, hvb]
      ring
    · rw [heavyReduced_from_a hu hva hvb hab j hja hjb]
      simp [heavyDemand, hab, hva, hvb, hja, hjb]
      rw [← hm v b j]
      ring
  by_cases hib : i.1 = b
  · have hi : i = (⟨b, hvb.symm⟩ : Without v) := Subtype.ext hib
    subst i
    by_cases hja : j.1 = a
    · have hj : j = (⟨a, hva.symm⟩ : Without v) := Subtype.ext hja
      subst j
      rw [(hu.heavy_contraction hn ha hb hab).1.symmetric, hu.symmetric,
        heavyReduced_ab hu hva hvb hab ha hb hmass, hskip]
      simp [heavyDemand, hab, hva, hvb]
      ring
    by_cases hjb : j.1 = b
    · have hj : j = (⟨b, hvb.symm⟩ : Without v) := Subtype.ext hjb
      subst j
      simp [heavyDemand, hab.symm, hu.diagonal,
        (hu.heavy_contraction hn ha hb hab).1.diagonal]
    · rw [heavyReduced_from_b hu hva hvb hab j hja hjb]
      simp [heavyDemand, hab, hab.symm, hva, hvb, hja, hjb]
      rw [← hm v a j]
      ring
  by_cases hja : j.1 = a
  · have hj : j = (⟨a, hva.symm⟩ : Without v) := Subtype.ext hja
    subst j
    rw [(hu.heavy_contraction hn ha hb hab).1.symmetric, hu.symmetric,
      heavyReduced_from_a hu hva hvb hab i hia hib]
    simp [heavyDemand, hab, hab.symm, hva, hvb, hia, hib]
    rw [← hm v b i]
    ring
  by_cases hjb : j.1 = b
  · have hj : j = (⟨b, hvb.symm⟩ : Without v) := Subtype.ext hjb
    subst j
    rw [(hu.heavy_contraction hn ha hb hab).1.symmetric, hu.symmetric,
      heavyReduced_from_b hu hva hvb hab i hia hib]
    simp [heavyDemand, hab, hab.symm, hva, hvb, hia, hib]
    rw [← hm v a i]
    ring
  rw [heavyReduced_outside hu i j hia hib hja hjb hz]
  simp [heavyDemand, hia, hib, hja, hjb]

/-- The demand incident to a vertex equals its deleted edge count. -/
theorem heavyDemand_incident {U : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ} (hu : TripleWeights U) (hq : 0 < q)
    (hm : ∀ i j k, 3 * (q : ℝ) * U i j k = m i j k)
    (hn : 5 ≤ Fintype.card V) {v a b : V}
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3) (hab : a ≠ b)
    (i : Without v) :
    ∑ k, m v i k =
      ∑ j, (heavyDemand q m v a b i j + heavyDemand q m v a b j i) := by
  have hc := hu.counts hq hm
  have hr := hu.heavy_counts hq hm hn ha hb hab
  have hedge := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Without v))) =>
    heavyReduced_edge_count hu hm hn ha hb hab i j
  simp only [Finset.sum_add_distrib] at hedge
  rw [hr.degree] at hedge
  have hold := sum_without_add v (fun j => ∑ k, m i j k)
  rw [hc.degree] at hold
  have hsym : (∑ k, m i v k) = ∑ k, m v i k := by
    apply Finset.sum_congr rfl
    intro k _
    exact hc.centers i v k
  rw [hsym] at hold
  rw [Finset.sum_add_distrib]
  omega

/-- The insertion demand equals three times the denominator. -/
theorem heavyDemand_total {U : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ} (hu : TripleWeights U) (hq : 0 < q)
    (hm : ∀ i j k, 3 * (q : ℝ) * U i j k = m i j k)
    (hn : 5 ≤ Fintype.card V) {v a b : V}
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3) (hab : a ≠ b) :
    ∑ i, ∑ j, heavyDemand q m v a b i j = 3 * q := by
  have hc := hu.counts hq hm
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Without v))) =>
    heavyDemand_incident hu hq hm hn ha hb hab i
  simp only [Finset.sum_add_distrib] at hsum
  have hswap :
      (∑ i : Without v, ∑ j : Without v, heavyDemand q m v a b j i) =
        ∑ i : Without v, ∑ j : Without v, heavyDemand q m v a b i j := by
    rw [Finset.sum_comm]
  rw [hswap] at hsum
  have hold := sum_without_add v (fun i => ∑ k, m v i k)
  have hdiag : (∑ k, m v v k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hc.arms, hc.centers, hc.diag]
  rw [hdiag, add_zero, hc.degree] at hold
  omega

#print axioms TripleWeights.heavy_counts
#print axioms heavyReduced_edge_count
#print axioms heavyDemand_incident
#print axioms heavyDemand_total

end
end FractionalCuts
