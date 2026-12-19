import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Real.Basic

/-!
# Leg assignment for tight chains

Two input marginals and edge masses give a doubly stochastic matrix on `Option W`.
The Birkhoff theorem gives this matrix as a convex combination of permutations on `Option W`.
Each permutation with mass more than `0` sends each vertex `u ≠ ⊤` to a larger vertex.
-/

namespace TightChain

open Finset Matrix
open scoped BigOperators

section LegFlow

variable {W : Type} [Fintype W] [LinearOrder W] [OrderTop W]

private def legRaw (l r : W → ℝ) (x : W → W → ℝ) (a : Option W) (v : W) : ℝ :=
  match a with
  | none => l v
  | some u => if u = ⊤ then r v else if u < v then x u v else 0

private noncomputable def legMatrix (l r : W → ℝ) (x : W → W → ℝ) :
    Matrix (Option W) (Option W) ℝ := fun a b =>
  let v : W := b.getD ⊤
  legRaw l r x a v / (if v = ⊤ then (2 : ℝ) else 1)

private lemma sum_option_getD_div (f : W → ℝ) :
    (∑ b : Option W, f (b.getD ⊤) / (if b.getD ⊤ = ⊤ then (2 : ℝ) else 1)) = ∑ v : W, f v := by
  rw [Fintype.sum_option]
  simp only [Option.getD_none, Option.getD_some, ↓reduceIte]
  have htop : f ⊤ / (2 : ℝ) = ∑ v : W, if v = ⊤ then f ⊤ / (2 : ℝ) else 0 := by
    simp
  rw [htop, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = ⊤
  · subst hv
    simp
  · simp [hv]

private lemma legMatrix_mem_doublyStochastic {l r : W → ℝ} {x : W → W → ℝ}
    (hl : ∀ v, 0 ≤ l v) (hr : ∀ v, 0 ≤ r v) (hx : ∀ u v, 0 ≤ x u v)
    (hl1 : ∑ v, l v = 1) (hr1 : ∑ v, r v = 1)
    (hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x u v else 0) = 1)
    (hin : ∀ v : W, l v + r v + (∑ u, if u < v then x u v else 0) = if v = ⊤ then 2 else 1) :
    legMatrix l r x ∈ doublyStochastic ℝ (Option W) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a with
    | none =>
      unfold legMatrix legRaw
      refine div_nonneg (hl _) ?_
      split_ifs <;> norm_num
    | some u =>
      unfold legMatrix legRaw
      dsimp only
      refine div_nonneg ?_ (by split_ifs <;> norm_num)
      split_ifs
      · exact hr _
      · exact hx _ _
      · exact le_rfl
  · intro a
    change (∑ b : Option W,
      legRaw l r x a (b.getD ⊤) / (if b.getD ⊤ = ⊤ then (2 : ℝ) else 1)) = 1
    rw [sum_option_getD_div (fun v => legRaw l r x a v)]
    cases a with
    | none => exact hl1
    | some u =>
      by_cases hu : u = ⊤
      · simpa [legRaw, hu] using hr1
      · simpa [legRaw, hu] using hout u hu
  · intro b
    let v : W := b.getD ⊤
    change (∑ a : Option W, legRaw l r x a v / (if v = ⊤ then (2 : ℝ) else 1)) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, Fintype.sum_option]
    have hsome :
        (∑ u : W, legRaw l r x (some u) v) =
          r v + ∑ u : W, if u < v then x u v else 0 := by
      have hpoint (u : W) :
          legRaw l r x (some u) v =
            (if u = ⊤ then r v else 0) + (if u < v then x u v else 0) := by
        by_cases hu : u = ⊤
        · subst hu
          simp [legRaw]
        · simp [legRaw, hu]
      rw [Finset.sum_congr rfl (fun u _ => hpoint u), Finset.sum_add_distrib]
      simp
    have hraw : legRaw l r x none v + ∑ u : W, legRaw l r x (some u) v =
        if v = ⊤ then (2 : ℝ) else 1 := by
      rw [hsome]
      simpa [legRaw, add_assoc] using hin v
    rw [hraw]
    by_cases hv : v = ⊤ <;> simp [hv]

/-- A local leg flow on `W` gives a convex combination of permutations on `Option W`. -/
theorem leg_assignment {W : Type} [Fintype W] [LinearOrder W] [OrderTop W]
    (l r : W → ℝ) (x : W → W → ℝ)
    (hl : ∀ v, 0 ≤ l v) (hr : ∀ v, 0 ≤ r v) (hx : ∀ u v, 0 ≤ x u v)
    (hl1 : ∑ v, l v = 1) (hr1 : ∑ v, r v = 1)
    (hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x u v else 0) = 1)
    (hin : ∀ v : W, l v + r v + (∑ u, if u < v then x u v else 0) = if v = ⊤ then 2 else 1) :
    ∃ μ : Equiv.Perm (Option W) → ℝ,
      (∀ σ, 0 ≤ μ σ) ∧ (∑ σ, μ σ = 1) ∧
      (∀ σ, 0 < μ σ → ∀ u : W, u ≠ ⊤ → u < (σ (some u)).getD ⊤) ∧
      (∀ v, (∑ σ, if (σ none).getD ⊤ = v then μ σ else 0) = l v) ∧
      (∀ v, (∑ σ, if (σ (some ⊤)).getD ⊤ = v then μ σ else 0) = r v) ∧
      (∀ u v, u ≠ (⊤ : W) →
        (∑ σ, if (σ (some u)).getD ⊤ = v then μ σ else 0) = if u < v then x u v else 0) := by
  have hM : legMatrix l r x ∈ doublyStochastic ℝ (Option W) :=
    legMatrix_mem_doublyStochastic hl hr hx hl1 hr1 hout hin
  obtain ⟨μ, hμ0, hμ1, hμM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry (a b : Option W) :
      (∑ σ : Equiv.Perm (Option W), if σ a = b then μ σ else 0) = legMatrix l r x a b := by
    calc
      _ = ∑ σ : Equiv.Perm (Option W), (μ σ • σ.permMatrix ℝ) a b := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, eq_comm]
      _ = (∑ σ : Equiv.Perm (Option W), μ σ • σ.permMatrix ℝ) a b := by
        rw [Finset.sum_apply, Finset.sum_apply]
      _ = legMatrix l r x a b := congrFun (congrFun hμM a) b
  have hmarg (a : Option W) (v : W) :
      (∑ σ : Equiv.Perm (Option W), if (σ a).getD ⊤ = v then μ σ else 0) = legRaw l r x a v := by
    by_cases hv : v = ⊤
    · subst hv
      have hsplit (σ : Equiv.Perm (Option W)) :
          (if (σ a).getD ⊤ = ⊤ then μ σ else 0) =
            (if σ a = none then μ σ else 0) + (if σ a = some ⊤ then μ σ else 0) := by
        cases hσa : σ a with
        | none => simp
        | some w =>
          by_cases hw : w = ⊤ <;> simp [hw]
      rw [Finset.sum_congr rfl (fun σ _ => hsplit σ), Finset.sum_add_distrib,
        hentry a none, hentry a (some ⊤)]
      simp only [legMatrix, Option.getD_none, Option.getD_some, ↓reduceIte]
      ring
    · have hpoint (σ : Equiv.Perm (Option W)) :
          (if (σ a).getD ⊤ = v then μ σ else 0) = (if σ a = some v then μ σ else 0) := by
        cases hσa : σ a with
        | none => simp [Ne.symm hv]
        | some w => simp
      rw [Finset.sum_congr rfl (fun σ _ => hpoint σ), hentry a (some v)]
      simp [legMatrix, hv]
  refine ⟨μ, hμ0, hμ1, ?_, ?_, ?_, ?_⟩
  · intro σ hσ u hu
    have hpos : 0 < legMatrix l r x (some u) (σ (some u)) := by
      rw [← hentry (some u) (σ (some u))]
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum
          (f := fun τ : Equiv.Perm (Option W) => if τ (some u) = σ (some u) then μ τ else 0)
          (fun τ _ => by dsimp only; split_ifs <;> [exact hμ0 τ; exact le_rfl])
          (Finset.mem_univ σ))
      simpa using hσ
    by_contra hnot
    simp [legMatrix, legRaw, hu, hnot] at hpos
  · intro v
    simpa [legRaw] using hmarg none v
  · intro v
    simpa [legRaw] using hmarg (some ⊤) v
  · intro u v hu
    simpa [legRaw, hu] using hmarg (some u) v

end LegFlow

#print axioms leg_assignment

end TightChain
