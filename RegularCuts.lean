import RegularPaths
import RegularVertical
import RegularDegree
import RegularRow
import RegularColumn

namespace RegularPaths

open Finset FractionalCuts CutObjectives

variable {k p : ℕ}

theorem regular_feasible (hk : 2 ≤ k) (hp : 1 ≤ p) :
    SubtourFeasible (point (k := k) (p := p)) := by
  refine ⟨point_symm, point_diag, point_nonneg hk, point_degree hk hp, ?_⟩
  intro S hS hproper
  rw [cut_point point_symm]
  by_contra hbound
  have hlt :
      (∑ i, along S i) + across S 0 + across S (Fin.last p) < 2 :=
    lt_of_not_ge hbound
  have halong_nonneg : 0 ≤ ∑ i, along S i :=
    sum_nonneg fun i _ => along_nonneg S i
  have hzero_nonneg : 0 ≤ across S 0 := across_nonneg hk S 0
  have hlast_nonneg : 0 ≤ across S (Fin.last p) :=
    across_nonneg hk S (Fin.last p)
  have uniform_false
      (j : Fin (p + 1))
      (hcols : ∀ (i : Fin k) (a b : Fin (p + 1)),
        (i, a) ∈ S ↔ (i, b) ∈ S)
      (hrow : ∀ a b : Fin k, (a, j) ∈ S ↔ (b, j) ∈ S) : False := by
    obtain ⟨u, hu⟩ := hS
    have hout : ∃ v, v ∉ S := by
      by_contra hall
      push_neg at hall
      exact hproper (eq_univ_of_forall hall)
    obtain ⟨v, hv⟩ := hout
    have huv : u ∈ S ↔ v ∈ S :=
      (hcols u.1 u.2 j).trans
        ((hrow u.1 v.1).trans (hcols v.1 j v.2))
    exact hv (huv.mp hu)
  by_cases hz : across S 0 < 1
  · by_cases hl : across S (Fin.last p) < 1
    · let i0 : Fin k := ⟨0, by omega⟩
      have hrow0 := across_small hk S 0 hz
      have hrowlast := across_small hk S (Fin.last p) hl
      by_cases hsame : (i0, 0) ∈ S ↔ (i0, Fin.last p) ∈ S
      · have hcols : ∀ (i : Fin k) (a b : Fin (p + 1)),
            (i, a) ∈ S ↔ (i, b) ∈ S := by
          intro i a b
          have hi_le : along S i ≤ ∑ j, along S j :=
            single_le_sum (fun j _ => along_nonneg S j) (mem_univ i)
          have hi_lt : along S i < 2 := by linarith
          apply along_middle S i hi_lt
          exact (hrow0 i i0).trans (hsame.trans (hrowlast i0 i))
        exact uniform_false 0 hcols hrow0
      · have hone : ∀ i : Fin k, 1 ≤ along S i := by
          intro i
          apply le_of_not_gt
          intro hi
          apply hsame
          exact (hrow0 i0 i).trans
            ((along_small S i hi 0 (Fin.last p)).trans (hrowlast i i0))
        have hsum : (k : ℝ) ≤ ∑ i, along S i := by
          calc
            (k : ℝ) = ∑ _ : Fin k, (1 : ℝ) := by simp
            _ ≤ ∑ i, along S i := sum_le_sum fun i _ => hone i
        have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
    · have hcols : ∀ (i : Fin k) (a b : Fin (p + 1)),
          (i, a) ∈ S ↔ (i, b) ∈ S := by
        intro i a b
        have hi_le : along S i ≤ ∑ j, along S j :=
          single_le_sum (fun j _ => along_nonneg S j) (mem_univ i)
        apply along_small S i
        linarith
      have hrow0 := across_small hk S 0 hz
      exact uniform_false 0 hcols hrow0
  · have hcols : ∀ (i : Fin k) (a b : Fin (p + 1)),
        (i, a) ∈ S ↔ (i, b) ∈ S := by
      intro i a b
      have hi_le : along S i ≤ ∑ j, along S j :=
        single_le_sum (fun j _ => along_nonneg S j) (mem_univ i)
      apply along_small S i
      linarith
    have hl : across S (Fin.last p) < 1 := by linarith
    have hrowlast := across_small hk S (Fin.last p) hl
    exact uniform_false (Fin.last p) hcols hrowlast

#print axioms regular_feasible

end RegularPaths
