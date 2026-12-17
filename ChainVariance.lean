import ChainTest
import SwapVariance

/-!
# Variance of degree-bounded chain moments

This file applies the sparse-swap bound to a moment matrix.
-/

namespace TerminalChains

open Finset Matrix

noncomputable section

variable {V T J : Type} [Fintype V] [DecidableEq V]
  [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

private def Bounded (V : Type*) [DecidableEq V] (d : ℕ) :=
  {S : Finset (V × V) // S.card ≤ d}

private noncomputable instance {d : ℕ} : Fintype (Bounded V d) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

private noncomputable instance {d : ℕ} : DecidableEq (Bounded V d) := Classical.decEq _

private def setPerm {d : ℕ} (s : Equiv.Perm V) : Bounded V d ≃ Bounded V d where
  toFun S := ⟨S.1.image (s.prodCongr s),by
    exact (card_image_le.trans S.2)⟩
  invFun S := ⟨S.1.image (s.symm.prodCongr s.symm),by
    exact (card_image_le.trans S.2)⟩
  left_inv S := by
    apply Subtype.ext
    change (S.1.image (s.prodCongr s)).image (s.symm.prodCongr s.symm) = S.1
    rw [image_image]
    have hf : (⇑(s.symm.prodCongr s.symm) ∘ ⇑(s.prodCongr s)) = id := by
      funext p
      exact (s.prodCongr s).symm_apply_apply p
    rw [hf,image_id]
  right_inv S := by
    apply Subtype.ext
    change (S.1.image (s.symm.prodCongr s.symm)).image (s.prodCongr s) = S.1
    rw [image_image]
    have hf : (⇑(s.prodCongr s) ∘ ⇑(s.symm.prodCongr s.symm)) = id := by
      funext p
      exact (s.prodCongr s).apply_symm_apply p
    rw [hf,image_id]

omit [Fintype V] in
private theorem setPerm_involutive {d : ℕ} (s : Equiv.Perm V)
    (hs : Function.Involutive s) : Function.Involutive (setPerm (d := d) s) := by
  intro S
  apply Subtype.ext
  change (S.1.image (s.prodCongr s)).image (s.prodCongr s) = S.1
  rw [image_image]
  have hf : (⇑(s.prodCongr s) ∘ ⇑(s.prodCongr s)) = id := by
    funext p
    rcases p with ⟨u,v⟩
    exact Prod.ext (hs u) (hs v)
  rw [hf,image_id]

omit [DecidableEq T] in
private theorem grouped_sum {d : ℕ} (R : T → Bounded V d) (y : T → ℝ)
    (F : Bounded V d → ℝ) :
    ∑ A : Bounded V d,
      (∑ i ∈ univ.filter (fun i => R i = A), y i) * F A =
        ∑ i : T, y i * F (R i) := by
  classical
  let g : T → ℝ := fun i => y i * F (R i)
  calc
    (∑ A : Bounded V d,
      (∑ i ∈ univ.filter (fun i => R i = A), y i) * F A) =
        ∑ A : Bounded V d, ∑ i ∈ univ.filter (fun i => R i = A), g i := by
      apply sum_congr rfl
      intro A _
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hRi := (mem_filter.mp hi).2
      simp [g,hRi]
    _ = ∑ i : T, g i := by
      simpa using sum_fiberwise_eq_sum_filter univ univ R g
    _ = ∑ i : T, y i * F (R i) := rfl

omit [DecidableEq T] in
private theorem grouped_bilinear {d : ℕ} (R : T → Bounded V d) (y : T → ℝ)
    (F : Bounded V d → Bounded V d → ℝ) :
    ∑ A : Bounded V d, ∑ B : Bounded V d,
      (∑ i ∈ univ.filter (fun i => R i = A), y i) *
        (∑ l ∈ univ.filter (fun l => R l = B), y l) * F A B =
      ∑ i : T, ∑ l : T, y i * y l * F (R i) (R l) := by
  classical
  let c : Bounded V d → ℝ := fun A =>
    ∑ i ∈ univ.filter (fun i => R i = A), y i
  calc
    (∑ A : Bounded V d, ∑ B : Bounded V d, c A * c B * F A B) =
        ∑ A : Bounded V d, c A * ∑ B : Bounded V d, c B * F A B := by
      apply sum_congr rfl
      intro A _
      rw [mul_sum]
      apply sum_congr rfl
      intro B _
      ring
    _ = ∑ i : T, y i * ∑ B : Bounded V d, c B * F (R i) B := by
      exact grouped_sum R y (fun A => ∑ B, c B * F A B)
    _ = ∑ i : T, y i * ∑ l : T, y l * F (R i) (R l) := by
      apply sum_congr rfl
      intro i _
      rw [grouped_sum R y (F (R i))]
    _ = ∑ i : T, ∑ l : T, y i * y l * F (R i) (R l) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      ring

omit [DecidableEq T] [DecidableEq J] in
/-- Sparse symmetries give a variance bound for a degree-bounded moment test. -/
theorem weighted_swap_variance {d K : ℕ} (m : Finset (V × V) → ℝ)
    (hpsd : Localizing.PSD d m) (σ : J → Equiv.Perm V)
    (hinv : ∀ j, Function.Involutive (σ j))
    (hsym : ∀ j S, m (S.image ((σ j).prodCongr (σ j))) = m S)
    (hK : ∀ S : Finset (V × V), S.card ≤ d →
      (univ.filter (fun j => S.image ((σ j).prodCongr (σ j)) ≠ S)).card ≤ K)
    (R : T → Finset (V × V)) (y : T → ℝ) (hR : ∀ i, (R i).card ≤ d) :
    let H := weighted (T := T) R y m
    ∑ j, (H ∅ - ∑ i, ∑ l,
      y i * y l * m ((R i).image ((σ j).prodCongr (σ j)) ∪ R l)) ≤
      2 * (K : ℝ) * H ∅ := by
  let U := Bounded V d
  let Rb : T → U := fun i => ⟨R i,hR i⟩
  let c : U → ℝ := fun A => ∑ i ∈ univ.filter (fun i => Rb i = A), y i
  let Q : Matrix U U ℝ := fun A B => m (A.1 ∪ B.1)
  let p : J → U ≃ U := fun j => setPerm (d := d) (σ j)
  have hQ : Q.PosSemidef := by
    constructor
    · rw [Matrix.IsHermitian]
      ext A B
      simp only [Matrix.conjTranspose_apply,starRingEnd_apply,star_trivial,Q]
      rw [union_comm]
    · intro x
      have h := hpsd U (fun A => A.1) x (fun A => A.2)
      change 0 ≤ ∑ A : U, ∑ B : U, x A * x B * m (A.1 ∪ B.1) at h
      change 0 ≤ ∑ A : U, x A * ∑ B : U, Q A B * x B
      calc
        0 ≤ ∑ A : U, ∑ B : U, x A * x B * m (A.1 ∪ B.1) := h
        _ = ∑ A : U, x A * ∑ B : U, Q A B * x B := by
          apply sum_congr rfl
          intro A _
          rw [mul_sum]
          apply sum_congr rfl
          intro B _
          simp only [Q]
          ring
  have hp_inv : ∀ j, Function.Involutive (p j) :=
    fun j => setPerm_involutive (σ j) (hinv j)
  have hQpres : ∀ j A B, Q (p j A) (p j B) = Q A B := by
    intro j A B
    change m (A.1.image ((σ j).prodCongr (σ j)) ∪
      B.1.image ((σ j).prodCongr (σ j))) = m (A.1 ∪ B.1)
    rw [← image_union]
    exact hsym j (A.1 ∪ B.1)
  have hpK : ∀ A, (univ.filter (fun j => p j A ≠ A)).card ≤ K := by
    intro A
    have heq : univ.filter (fun j => p j A ≠ A) =
        univ.filter (fun j => A.1.image ((σ j).prodCongr (σ j)) ≠ A.1) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro h heq
        apply h
        apply Subtype.ext
        exact heq
      · intro h heq
        apply h
        exact congrArg Subtype.val heq
    rw [heq]
    exact hK A.1 A.2
  have hswap := SwapVariance.swap_variance Q hQ p hp_inv hQpres K hpK c
  have hbase :
      (∑ A : U, ∑ B : U, c A * c B * Q A B) = weighted R y m ∅ := by
    change (∑ A : U, ∑ B : U,
      (∑ i ∈ univ.filter (fun i => Rb i = A), y i) *
        (∑ l ∈ univ.filter (fun l => Rb l = B), y l) * m (A.1 ∪ B.1)) = _
    calc
      _ = ∑ i : T, ∑ l : T, y i * y l * m ((Rb i).1 ∪ (Rb l).1) :=
        grouped_bilinear (V := V) Rb y (fun A B => m (A.1 ∪ B.1))
      _ = weighted R y m ∅ := by rw [weighted_eq]; simp [Rb]
  have hshift (j : J) :
      (∑ A : U, ∑ B : U, c A * c B * Q (p j A) B) =
        ∑ i : T, ∑ l : T,
          y i * y l * m ((R i).image ((σ j).prodCongr (σ j)) ∪ R l) := by
    change (∑ A : U, ∑ B : U,
      (∑ i ∈ univ.filter (fun i => Rb i = A), y i) *
        (∑ l ∈ univ.filter (fun l => Rb l = B), y l) *
          m (A.1.image ((σ j).prodCongr (σ j)) ∪ B.1)) = _
    calc
      _ = ∑ i : T, ∑ l : T, y i * y l *
          m ((Rb i).1.image ((σ j).prodCongr (σ j)) ∪ (Rb l).1) :=
        grouped_bilinear (V := V) Rb y (fun A B =>
          m (A.1.image ((σ j).prodCongr (σ j)) ∪ B.1))
      _ = _ := rfl
  simp_rw [mul_sub,sum_sub_distrib] at hswap
  rw [hbase] at hswap
  simp_rw [hshift] at hswap
  simpa [sum_sub_distrib] using hswap

#print axioms weighted_swap_variance

end

end TerminalChains
