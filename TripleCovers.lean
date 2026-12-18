import TripleCounts
import Mathlib.Combinatorics.Hall.Basic

/-!
# Permutation covers of a scaled triple projection

Orient the three edges of each triple cyclically. Each vertex has equal
incoming and outgoing degree. A matching removes one unit of each degree.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem positive_permutation {d : ℕ} (hd : 0 < d)
    (a : V → V → ℕ) (hr : ∀ i, ∑ j, a i j = d) (hc : ∀ j, ∑ i, a i j = d) :
    ∃ p : Equiv.Perm V, ∀ i, 0 < a i (p i) := by
  let f := fun i => univ.filter fun j => 0 < a i j
  have hall (S : Finset V) : S.card ≤ (S.biUnion f).card := by
    let T := S.biUnion f
    have hh (i : V) (hi : i ∈ S) : ∑ j ∈ T, a i j = d := by
      rw [← hr i]
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact Nat.eq_zero_of_not_pos (fun h =>
        hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      S.card * d = ∑ i ∈ S, ∑ j ∈ T, a i j := by
        rw [sum_congr rfl hh,sum_const,smul_eq_mul]
      _ ≤ ∑ i, ∑ j ∈ T, a i j := sum_le_sum_of_subset (subset_univ S)
      _ = T.card * d := by rw [sum_comm]; simp [hc]
  obtain ⟨g,hg,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),fun i => (mem_filter.mp (hf i)).2⟩

/-- An integer matrix with constant row and column sums decomposes
without a change of scale. -/
theorem permutation_layers (d : ℕ) (a : V → V → ℕ)
    (hr : ∀ i, ∑ j, a i j = d) (hc : ∀ j, ∑ i, a i j = d) :
    ∃ p : Fin d → Equiv.Perm V, ∀ i j,
      (∑ s, if p s i = j then 1 else 0) = a i j := by
  induction d generalizing a with
  | zero =>
    refine ⟨fun _ => Equiv.refl V,fun i j => ?_⟩
    have h := single_le_sum (f := a i) (fun k _ => Nat.zero_le _) (mem_univ j)
    rw [hr] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ d ih =>
    obtain ⟨p,hp⟩ := positive_permutation (Nat.succ_pos d) a hr hc
    let b (i j : V) := a i j - if p i = j then 1 else 0
    have he (i j : V) : (if p i = j then 1 else 0) + b i j = a i j := by
      unfold b
      by_cases h : p i = j
      · subst j
        simp only [if_true]
        have := hp i
        omega
      simp [h]
    have hrow (i) : ∑ j, b i j = d := by
      have h := hr i
      simp_rw [← he,sum_add_distrib] at h
      simp at h
      omega
    have hcol (j) : ∑ i, b i j = d := by
      have h := hc j
      simp_rw [← he,sum_add_distrib] at h
      simp [Equiv.apply_eq_iff_eq_symm_apply] at h
      omega
    obtain ⟨ps,hps⟩ := ih b hrow hcol
    refine ⟨Fin.cons p ps,fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hps]
    exact he i j

variable {q : ℕ} {m : V → V → V → ℕ}

omit [DecidableEq V] in
/-- One orientation of each triangle gives equal degrees at each vertex. -/
theorem TripleCounts.orient (hm : TripleCounts q m) :
    ∃ a : V → V → ℕ, (∀ i, ∑ j, a i j = 3*q) ∧ (∀ j, ∑ i, a i j = 3*q) ∧
      ∀ i j, a i j + a j i = ∑ l, m i j l := by
  let e := Fintype.equivFin V
  let t := fun i => (e i).val
  have ht : Function.Injective t := fun _ _ h => e.injective (Fin.ext h)
  let f (i j l : V) :=
    if (t i < t j ∧ t j < t l) ∨ (t j < t l ∧ t l < t i) ∨ (t l < t i ∧ t i < t j)
    then m i j l else 0
  let a (i j : V) := ∑ l, f i j l
  have hcyc (i j l : V) : f j i l = f i l j := by
    unfold f
    rw [hm.centers j i l,hm.arms i j l]
    congr 1
    all_goals first | rfl | exact propext (by tauto)
  have hbal (i : V) : ∑ j, a j i = ∑ j, a i j := by
    unfold a
    rw [sum_comm]
    exact sum_congr rfl (fun l _ => sum_congr rfl (fun j _ => hcyc i j l))
  have hpair (i j : V) : a i j + a j i = ∑ l, m i j l := by
    rw [show a i j = ∑ l, f i j l from rfl,show a j i = ∑ l, f j i l from rfl,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    unfold f
    rw [hm.centers j i l]
    by_cases h : t i = t j
    · have h' := ht h
      subst j
      rw [hm.arms i i l,hm.centers i l i,hm.diag]
      simp
    by_cases h' : t j = t l
    · have h'' := ht h'
      subst l
      simp [hm.diag]
    by_cases h'' : t i = t l
    · have h''' := ht h''
      subst l
      rw [hm.centers i j i,hm.diag]
      simp
    split_ifs <;> omega
  have hrow (i : V) : ∑ j, a i j = 3*q := by
    have h : (∑ j, a i j) + ∑ j, a j i = 6*q := by
      rw [← sum_add_distrib]
      simp_rw [hpair,hm.degree]
    rw [hbal] at h
    omega
  exact ⟨a,hrow,fun j => (hbal j).trans (hrow j),hpair⟩

/-- Each denominator gives the necessary number of permutation covers.
A cover can contain more than one cycle. Cycles of length two are possible. -/
theorem TripleCounts.covers (hm : TripleCounts q m) :
    ∃ p : Fin (3*q) → Equiv.Perm V, (∀ s i, p s i ≠ i) ∧
      ∀ i j, (∑ s, ((if p s i = j then 1 else 0) + (if p s j = i then 1 else 0))) =
        ∑ l, m i j l := by
  obtain ⟨a,hr,hc,hp⟩ := hm.orient
  obtain ⟨p,h⟩ := permutation_layers _ a hr hc
  refine ⟨p,?_,fun i j => by rw [sum_add_distrib,h,h,hp]⟩
  intro s i hi
  have hz := hp i i
  have hd (l : V) : m i i l = 0 := by rw [hm.arms,hm.centers,hm.diag]
  simp [hd] at hz
  have hle := single_le_sum (s := univ) (f := fun u : Fin (3*q) => if p u i = i then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ s)
  rw [h,hz] at hle
  simp [hi] at hle

#print axioms TripleCounts.covers

end
end FractionalCuts
