import PathSplitSquares

/-!
# Degree of a finite restriction

A function of finitely many labels has degree at most the sum of their indicator degrees.
-/

namespace PathSplitSquares

open Finset

noncomputable section

private theorem prod_mem_space {Ω K : Type} [DecidableEq K] (D : DegreeSystem Ω)
    (q : ℕ) (T : Finset K) (a : K → Ω → ℝ)
    (ha : ∀ k ∈ T, a k ∈ D.space q) :
    (∏ k ∈ T, a k) ∈ D.space (T.card * q) := by
  induction T using Finset.induction_on with
  | empty =>
      simpa using D.const_mem 1
  | @insert k T hk ih =>
      rw [Finset.prod_insert hk]
      have hmul := D.mul_mem (ha k (mem_insert_self k T))
        (ih fun j hj => ha j (mem_insert_of_mem hj))
      simpa [card_insert_of_not_mem hk, Nat.add_mul, Nat.add_comm] using hmul

/-- A function of the labels on `S` has degree at most `S.card * q`. -/
theorem degree_restriction {Ω V J : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] (D : DegreeSystem Ω) (q : ℕ)
    (p : Ω → V → J)
    (h : ∀ v j, (fun ω => if p ω v = j then (1 : ℝ) else 0) ∈ D.space q)
    (S : Finset V) (f : Ω → ℝ)
    (hf : ∀ ω τ, (∀ v ∈ S, p ω v = p τ v) → f ω = f τ) :
    f ∈ D.space (S.card * q) := by
  classical
  let indicator : (S → J) → Ω → ℝ := fun a ω =>
    ∏ v : S, if p ω v.1 = a v then (1 : ℝ) else 0
  let realized (a : S → J) : Prop := ∃ ω, ∀ v : S, p ω v.1 = a v
  let coefficient (a : S → J) : ℝ :=
    if ha : realized a then f (Classical.choose ha) else 0
  have hi (a : S → J) : indicator a ∈ D.space (S.card * q) := by
    have hm := prod_mem_space D q (univ : Finset S)
      (fun v ω => if p ω v.1 = a v then (1 : ℝ) else 0)
      (fun v _ => h v.1 (a v))
    have hfun : (∏ v : S, fun ω => if p ω v.1 = a v then (1 : ℝ) else 0) =
        indicator a := by
      funext ω
      simp only [indicator, Finset.prod_apply]
    rw [← hfun]
    simpa using hm
  let F : Ω → ℝ := ∑ a : S → J, coefficient a • indicator a
  have hF : F ∈ D.space (S.card * q) := by
    dsimp only [F]
    exact sum_mem fun a _ => (D.space (S.card * q)).smul_mem _ (hi a)
  have hF_eq : F = f := by
    funext ω
    let a₀ : S → J := fun v => p ω v.1
    have hind (a : S → J) : indicator a ω = if a = a₀ then 1 else 0 := by
      by_cases ha : a = a₀
      · subst a
        simp [indicator, a₀]
      · rw [if_neg ha]
        rcases Function.ne_iff.mp ha with ⟨v, hv⟩
        have hpv : p ω v.1 ≠ a v := by
          have := Ne.symm hv
          simpa only [a₀] using this
        apply prod_eq_zero (i := v)
        · exact mem_univ v
        · simp [hpv]
    have ha₀ : realized a₀ := by
      refine ⟨ω, ?_⟩
      intro v
      rfl
    have hcoeff : coefficient a₀ = f ω := by
      dsimp only [coefficient]
      rw [dif_pos ha₀]
      apply hf (Classical.choose ha₀) ω
      intro v hv
      exact (Classical.choose_spec ha₀ ⟨v, hv⟩).trans rfl
    simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hind]
    simp [hcoeff]
  rw [← hF_eq]
  exact hF

#print axioms degree_restriction

end

end PathSplitSquares
