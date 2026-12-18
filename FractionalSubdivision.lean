import CutObjectives
import Mathlib.Tactic

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def subdivide (x z : V → V → ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some a => ∑ b, z a b
  | some a, none => ∑ b, z a b
  | some a, some b => x a b - z a b

private def someEmbedding : V ↪ Option V :=
  ⟨some, Option.some_injective V⟩

private def someSet (A : Finset V) : Finset (Option V) :=
  A.map someEmbedding

private def project (S : Finset (Option V)) : Finset V :=
  univ.filter fun a => some a ∈ S

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem mem_someSet (A : Finset V) (a : V) :
    some a ∈ someSet A ↔ a ∈ A := by
  simp [someSet, someEmbedding]

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem none_not_mem_someSet (A : Finset V) :
    none ∉ someSet A := by
  simp [someSet, someEmbedding]

private theorem eq_someSet (S : Finset (Option V)) (hnone : none ∉ S) :
    S = someSet (project S) := by
  ext a
  cases a with
  | none => simp [hnone]
  | some a => simp [project]

private theorem someSet_compl (A : Finset V) :
    (someSet A)ᶜ = insert none (someSet Aᶜ) := by
  ext a
  cases a with
  | none => simp
  | some a => simp

private theorem cut_someSet (x z : V → V → ℝ) (A : Finset V) :
    cutWeight (subdivide x z) (someSet A) =
      cutWeight x A + ∑ a ∈ A, ∑ b ∈ A, z a b := by
  unfold cutWeight crossWeight
  rw [someSet_compl]
  change (∑ u ∈ A.map someEmbedding,
    ∑ v ∈ insert none (someSet Aᶜ), subdivide x z u v) = _
  rw [sum_map A someEmbedding]
  calc
    (∑ a ∈ A, ∑ v ∈ insert none (someSet Aᶜ),
        subdivide x z (some a) v) =
        ∑ a ∈ A, ((∑ b ∈ Aᶜ, x a b) + ∑ b ∈ A, z a b) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [sum_insert (none_not_mem_someSet Aᶜ)]
      change (∑ b, z a b) +
        (∑ b ∈ Aᶜ.map someEmbedding, subdivide x z (some a) b) = _
      rw [sum_map Aᶜ someEmbedding]
      simp only [someEmbedding, subdivide]
      have hz := sum_add_sum_compl A (z a)
      rw [Finset.sum_sub_distrib]
      linarith
    _ = _ := by rw [Finset.sum_add_distrib]

/-- The cut without the new vertex has the initial cut weight plus the internal subdivision weight. -/
theorem cutWeight_subdivide_without_none (x z : V → V → ℝ)
    (S : Finset (Option V)) (hnone : none ∉ S) :
    ∃ A : Finset V, (∀ a, a ∈ A ↔ some a ∈ S) ∧
      cutWeight (subdivide x z) S =
        cutWeight x A + ∑ a ∈ A, ∑ b ∈ A, z a b := by
  refine ⟨project S, ?_, ?_⟩
  · intro a
    simp [project]
  · calc
      cutWeight (subdivide x z) S =
          cutWeight (subdivide x z) (someSet (project S)) := by
        exact congrArg (cutWeight (subdivide x z)) (eq_someSet S hnone)
      _ = _ := cut_someSet x z (project S)

/-- Subdivision keeps feasibility for the tour relaxation. -/
theorem subdivide_feasible (x z : V → V → ℝ) (hx : SubtourFeasible x)
    (hzsymm : ∀ a b, z a b = z b a)
    (hznonneg : ∀ a b, 0 ≤ z a b) (hzle : ∀ a b, z a b ≤ x a b)
    (hztotal : ∑ a, ∑ b, z a b = 2) :
    SubtourFeasible (subdivide x z) := by
  have hzdiag (a : V) : z a a = 0 := by
    have hzero := hx.diag_zero a
    have hlo := hznonneg a a
    have hhi := hzle a a
    linarith
  have hsymm : ∀ a b, subdivide x z a b = subdivide x z b a := by
    intro a b
    cases a <;> cases b <;> simp [subdivide, hx.symm, hzsymm]
  have hydiag : ∀ a, subdivide x z a a = 0 := by
    intro a
    cases a with
    | none => rfl
    | some a => simp [subdivide, hx.diag_zero, hzdiag]
  have hyrow : ∀ a, ∑ b, subdivide x z a b = 2 := by
    intro a
    rw [Fintype.sum_option]
    cases a with
    | none => simp [subdivide, hztotal]
    | some a =>
        simp only [subdivide]
        have hxrow := hx.row_sum a
        rw [Finset.sum_sub_distrib]
        linarith
  refine ⟨hsymm, hydiag, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b
    · simp [subdivide]
    · simp [subdivide]
      exact Finset.sum_nonneg fun _ _ => hznonneg _ _
    · simp [subdivide]
      exact Finset.sum_nonneg fun _ _ => hznonneg _ _
    · simp [subdivide]
      exact hzle _ _
  · intro a
    unfold degree cutWeight crossWeight
    rw [sum_singleton]
    have hpartition := sum_add_sum_compl {a} (subdivide x z a)
    simp only [sum_singleton, hydiag, zero_add] at hpartition
    linarith [hyrow a]
  · intro S hS hproper
    have hwithout (U : Finset (Option V)) (hnone : none ∉ U)
        (hU : U.Nonempty) : 2 ≤ cutWeight (subdivide x z) U := by
      let A := project U
      have hUeq : U = someSet A := eq_someSet U hnone
      have hA : A.Nonempty := by
        by_cases hempty : A = ∅
        · exfalso
          apply hU.ne_empty
          rw [hUeq, hempty]
          simp [someSet]
        · exact Finset.nonempty_iff_ne_empty.mpr hempty
      rw [hUeq, cut_someSet]
      by_cases hAuniv : A = univ
      · rw [hAuniv]
        simp [cutWeight, crossWeight, hztotal]
      · have hxcut := hx.subtour A hA hAuniv
        have hzinside : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, z a b := by
          apply Finset.sum_nonneg
          intro a ha
          exact Finset.sum_nonneg fun b hb => hznonneg a b
        linarith
    by_cases hnone : none ∈ S
    · rw [← cutWeight_compl hsymm S]
      apply hwithout Sᶜ
      · simpa
      · have hout : ∃ a, a ∉ S := by
          by_cases h : ∃ a, a ∉ S
          · exact h
          · exfalso
            apply hproper
            apply Finset.eq_univ_iff_forall.mpr
            intro a
            by_cases ha : a ∈ S
            · exact ha
            · exact (h ⟨a, ha⟩).elim
        obtain ⟨a, ha⟩ := hout
        exact ⟨a, by simp [ha]⟩
    · exact hwithout S hnone hS

omit [DecidableEq V] in
/-- Subdivision divides the initial cost into two terms. -/
theorem objective_subdivide (x z : V → V → ℝ)
    (hzsymm : ∀ a b, z a b = z b a)
    (d : Option V → Option V → ℝ) (hdsymm : ∀ a b, d a b = d b a) :
    objective d (subdivide x z) =
      objective (fun a b => d (some a) (some b)) x +
      objective (fun a b => d none (some a) + d none (some b) -
        d (some a) (some b)) z := by
  unfold objective
  rw [Fintype.sum_option]
  simp only [subdivide, zero_mul, Fintype.sum_option]
  simp_rw [hdsymm (some _) none]
  have hrowexpand : (∑ a, d none (some a) * ∑ b, z a b) =
      ∑ a, ∑ b, d none (some a) * z a b := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hxexpand : (∑ a, ∑ b,
      d (some a) (some b) * (x a b - z a b)) =
      (∑ a, ∑ b, d (some a) (some b) * x a b) -
      ∑ a, ∑ b, d (some a) (some b) * z a b := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hsplit : (∑ a, (d none (some a) * (∑ b, z a b) +
      ∑ b, d (some a) (some b) * (x a b - z a b))) =
      (∑ a, d none (some a) * ∑ b, z a b) +
      ∑ a, ∑ b, d (some a) (some b) * (x a b - z a b) := by
    rw [Finset.sum_add_distrib]
  have heexpand : (∑ a, ∑ b,
      (d none (some a) + d none (some b) - d (some a) (some b)) * z a b) =
      (∑ a, ∑ b, d none (some a) * z a b) +
      (∑ a, ∑ b, d none (some b) * z a b) -
      ∑ a, ∑ b, d (some a) (some b) * z a b := by
    calc
      _ = ∑ a, ∑ b, (d none (some a) * z a b +
          d none (some b) * z a b - d (some a) (some b) * z a b) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : (∑ a, ∑ b, d none (some b) * z a b) =
      ∑ a, ∑ b, d none (some a) * z a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hzsymm]
  rw [hsplit, hrowexpand, hxexpand, heexpand, hswap]
  ring

#print axioms subdivide_feasible
#print axioms cutWeight_subdivide_without_none
#print axioms objective_subdivide

end
end FractionalCuts
