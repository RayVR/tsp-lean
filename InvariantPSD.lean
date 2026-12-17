import Localizing
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Permutation-invariant restricted moment tests imply full positive semidefiniteness.
-/

namespace InvariantPSD

open Finset

noncomputable section



private theorem exists_negative_eigenvector
    {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M.IsHermitian) (z : α → ℝ)
    (hz : star z ⬝ᵥ M.mulVec z < 0) :
    ∃ (lam : ℝ) (v : α → ℝ) (a : α),
      lam < 0 ∧ v a ≠ 0 ∧ M.mulVec v = lam • v := by
  have hnot : ¬ M.PosSemidef := by
    intro h
    exact (not_lt_of_ge (h.2 z)) hz
  have hneg : ∃ j : α, hM.eigenvalues j < 0 := by
    by_contra hall
    push_neg at hall
    exact hnot (hM.posSemidef_of_eigenvalues_nonneg hall)
  obtain ⟨j,hj⟩ := hneg
  let v : α → ℝ :=
    (WithLp.equiv 2 ((i : α) → (fun _ => ℝ) i)) (hM.eigenvectorBasis j)
  have hv : v ≠ 0 := by
    intro hv
    have hzv : hM.eigenvectorBasis j = 0 := by
      apply (WithLp.equiv 2 ((i : α) → (fun _ => ℝ) i)).injective
      simpa [v] using hv
    exact (hM.eigenvectorBasis.toBasis.ne_zero j) hzv
  have hcoord : ∃ a, v a ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv (funext hall)
  obtain ⟨a,ha⟩ := hcoord
  exact ⟨hM.eigenvalues j,v,a,hj,ha,hM.mulVec_eigenvectorBasis j⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

private def rename (σ : Equiv.Perm I) (U : Finset (I × I)) : Finset (I × I) :=
  U.image (σ.prodCongr σ)

private def endpoints (U : Finset (I × I)) : Finset I :=
  U.image Prod.fst ∪ U.image Prod.snd

private def stabilizerIn (G : Subgroup (Equiv.Perm I)) (A : Finset I) : Subgroup G where
  carrier := {σ | ∀ a ∈ A, σ.1 a = a}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ a ha
    simp [hσ a ha,hτ a ha]
  inv_mem' := by
    intro σ hσ a ha
    apply σ.1.injective
    simp [hσ a ha]

omit [Fintype I] in
private theorem endpoints_card_le (U : Finset (I × I)) :
    (endpoints U).card ≤ 2 * U.card := by
  unfold endpoints
  have h₁ : (U.image Prod.fst).card ≤ U.card := card_image_le
  have h₂ : (U.image Prod.snd).card ≤ U.card := card_image_le
  exact (card_union_le _ _).trans (by omega)

omit [Fintype I] in
private theorem mem_endpoints_left {U : Finset (I × I)} {a b : I}
    (h : (a,b) ∈ U) : a ∈ endpoints U := by
  exact mem_union_left _ (mem_image.mpr ⟨(a,b),h,rfl⟩)

omit [Fintype I] in
private theorem mem_endpoints_right {U : Finset (I × I)} {a b : I}
    (h : (a,b) ∈ U) : b ∈ endpoints U := by
  exact mem_union_right _ (mem_image.mpr ⟨(a,b),h,rfl⟩)

omit [Fintype I] in
private theorem rename_union (σ : Equiv.Perm I) (U W : Finset (I × I)) :
    rename σ (U ∪ W) = rename σ U ∪ rename σ W := by
  unfold rename
  rw [image_union]

omit [Fintype I] in
private theorem rename_mul (σ τ : Equiv.Perm I) (U : Finset (I × I)) :
    rename (σ * τ) U = rename σ (rename τ U) := by
  unfold rename
  rw [image_image]
  congr 1

omit [Fintype I] in
private theorem rename_one (U : Finset (I × I)) : rename 1 U = U := by
  simp [rename]

omit [Fintype I] in
private theorem rename_inv (σ : Equiv.Perm I) (U : Finset (I × I)) :
    rename σ⁻¹ (rename σ U) = U := by
  rw [← rename_mul]
  simp [rename_one]

omit [Fintype I] in
private theorem rename_card (σ : Equiv.Perm I) (U : Finset (I × I)) :
    (rename σ U).card = U.card := by
  unfold rename
  exact card_image_of_injective _ (σ.prodCongr σ).injective

omit [Fintype I] in
private theorem rename_eq_self_of_fix {σ : Equiv.Perm I} {U : Finset (I × I)}
    (hσ : ∀ a ∈ endpoints U, σ a = a) : rename σ U = U := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rcases q with ⟨a,b⟩
    simpa [hσ a (mem_endpoints_left hq),hσ b (mem_endpoints_right hq)] using hq
  · intro p hp
    rcases p with ⟨a,b⟩
    have ha := hσ a (mem_endpoints_left hp)
    have hb := hσ b (mem_endpoints_right hp)
    exact mem_image.mpr ⟨(a,b),hp,by simp [ha,hb]⟩

omit [Fintype I] [DecidableEq I] in
private theorem sum_left_perm {G : Subgroup (Equiv.Perm I)} [Fintype G]
    {T : Type} [Fintype T]
    (σ : G) (f : G × T → ℝ) :
    (∑ a : G × T, f (σ * a.1,a.2)) = ∑ a : G × T, f a := by
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro i hi
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => f (τ,i))

/-- Subgroup-invariant restricted tests imply the full moment-matrix condition. -/
theorem psd_of_subgroup (G : Subgroup (Equiv.Perm I))
    (d : ℕ) (m : Finset (I × I) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm I), σ ∈ G → ∀ U,
      m (U.image (σ.prodCongr σ)) = m U)
    (hrestricted :
      ∀ (T : Type) [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ),
        (∀ i, (S i).card ≤ d) →
        ∀ (A : Finset I), A.card ≤ 2*d →
          (∀ σ : Equiv.Perm I, σ ∈ G → (∀ a ∈ A, σ a = a) → ∀ U,
            (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) =
              ∑ i, y i * m (U ∪ S i)) →
          0 ≤ ∑ i, ∑ j, y i * y j * m (S i ∪ S j)) :
    Localizing.PSD d m := by
  classical
  letI := Fintype.ofFinite G
  have hpermR : ∀ (σ : G) U, m (rename σ.1 U) = m U := by
    intro σ U
    exact hperm σ.1 σ.2 U
  intro T _ S y hS
  by_contra hnonneg
  have hneg : (∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j)) < 0 :=
    lt_of_not_ge hnonneg
  let R : G × T → Finset (I × I) := fun a => rename a.1.1 (S a.2)
  let K : Matrix (G × T) (G × T) ℝ :=
    fun a b => m (R a ∪ R b)
  let z : G × T → ℝ := fun a => if a.1 = 1 then y a.2 else 0
  have hK : K.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply,starRingEnd_apply,star_trivial]
    exact congrArg m (union_comm (R b) (R a))
  have hz : star z ⬝ᵥ K.mulVec z < 0 := by
    change (∑ a : G × T, z a * ∑ b : G × T, K a b * z b) < 0
    rw [Fintype.sum_prod_type_right]
    simp_rw [Fintype.sum_prod_type_right]
    simp [z,K,R,rename_one]
    calc
      (∑ i : T, y i * ∑ j : T, m (S i ∪ S j) * y j) =
          ∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j) := by
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
      _ < 0 := hneg
  obtain ⟨lam,v,a₀,hlam,hva₀,heigen⟩ :=
    exists_negative_eigenvector K hK z hz
  have hRact (σ : G) (a : G × T) :
      R (σ * a.1,a.2) = rename σ.1 (R a) := by
    change rename (σ.1 * a.1.1) (S a.2) = rename σ.1 (rename a.1.1 (S a.2))
    exact rename_mul σ.1 a.1.1 (S a.2)
  have hKact (σ : G) (a b : G × T) :
      K a (σ * b.1,b.2) = K (σ⁻¹ * a.1,a.2) b := by
    have hp := hpermR σ⁻¹ (R a ∪ R (σ * b.1,b.2))
    rw [rename_union,hRact] at hp
    change m (rename σ.1⁻¹ (R a) ∪ rename σ.1⁻¹ (rename σ.1 (R b))) = _ at hp
    rw [rename_inv] at hp
    change m (R a ∪ R (σ * b.1,b.2)) = m (R (σ⁻¹ * a.1,a.2) ∪ R b)
    rw [hRact,hRact]
    exact hp.symm
  have hv_eq_of_R_eq {a b : G × T} (hab : R a = R b) : v a = v b := by
    have hea := congrFun heigen a
    have heb := congrFun heigen b
    have hrow : K.mulVec v a = K.mulVec v b := by
      simp only [Matrix.mulVec]
      apply sum_congr rfl
      intro c hc
      change m (R a ∪ R c) * v c = m (R b ∪ R c) * v c
      rw [hab]
    simp only [Pi.smul_apply,smul_eq_mul] at hea heb
    rw [hrow,heb] at hea
    exact (mul_left_cancel₀ (ne_of_lt hlam) hea.symm)
  let A := endpoints (R a₀)
  have hA : A.card ≤ 2*d := by
    exact (endpoints_card_le (R a₀)).trans (Nat.mul_le_mul_left 2 (by
      change (rename a₀.1 (S a₀.2)).card ≤ d
      rw [rename_card]
      exact hS a₀.2))
  let H := stabilizerIn G A
  let w : G × T → ℝ := fun a =>
    ∑ ρ : H, v (ρ.1⁻¹ * a.1,a.2)
  have hRfix (ρ : H) : R (ρ.1⁻¹ * a₀.1,a₀.2) = R a₀ := by
    rw [hRact]
    apply rename_eq_self_of_fix
    exact (ρ⁻¹).property
  have hw_at : w a₀ = Fintype.card H * v a₀ := by
    simp only [w,hv_eq_of_R_eq (hRfix _),sum_const,nsmul_eq_mul]
    rw [card_univ]
  have hHpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hwa₀ : w a₀ ≠ 0 := by
    rw [hw_at]
    exact mul_ne_zero (by exact_mod_cast (ne_of_gt hHpos)) hva₀
  have htranslate (ρ : H) (a : G × T) :
      ∑ b : G × T, K a b * v (ρ.1⁻¹ * b.1,b.2) =
        lam * v (ρ.1⁻¹ * a.1,a.2) := by
    let e : (G × T) ≃ (G × T) :=
      (Equiv.mulLeft ρ.1).prodCongr (Equiv.refl T)
    rw [← Equiv.sum_comp e]
    change (∑ b : G × T,
      K a (ρ.1 * b.1,b.2) * v (ρ.1⁻¹ * (ρ.1 * b.1),b.2)) = _
    simp only [hKact,inv_mul_cancel_left]
    have he := congrFun heigen (ρ.1⁻¹ * a.1,a.2)
    simp only [Matrix.mulVec,Pi.smul_apply,smul_eq_mul] at he
    simpa only [inv_mul_cancel_left] using he
  have heigen_w : K.mulVec w = lam • w := by
    funext a
    change (∑ b, K a b * w b) = lam * w a
    simp only [w]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro ρ hρ
    exact htranslate ρ a
  have hwact (τ : H) (a : G × T) :
      w (τ.1 * a.1,a.2) = w a := by
    simp only [w]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    simp [mul_assoc]
  have hinvariant :
      ∀ σ : Equiv.Perm I, σ ∈ G → (∀ a ∈ A, σ a = a) → ∀ U,
        (∑ a, w a * m (rename σ U ∪ R a)) =
          ∑ a, w a * m (U ∪ R a) := by
    intro σ hσG hσ U
    let σG : G := ⟨σ,hσG⟩
    let τ : H := ⟨σG,hσ⟩
    calc
      (∑ a, w a * m (rename σ U ∪ R a)) =
          ∑ a, w a * m (U ∪ rename σ⁻¹ (R a)) := by
        apply sum_congr rfl
        intro a ha
        congr 1
        have hp := hpermR σG⁻¹ (rename σ U ∪ R a)
        change m (rename σ⁻¹ (rename σ U ∪ R a)) = m (rename σ U ∪ R a) at hp
        rw [rename_union,rename_inv] at hp
        exact hp.symm
      _ = ∑ a, w (σG * a.1,a.2) * m (U ∪ R a) := by
        rw [← sum_left_perm σG]
        apply sum_congr rfl
        intro a ha
        rw [hRact,rename_inv]
      _ = ∑ a, w a * m (U ∪ R a) := by
        apply sum_congr rfl
        intro a ha
        rw [hwact τ a]
  have hsum_sq_pos : 0 < ∑ a : G × T, w a * w a := by
    rw [← add_sum_erase univ (fun a => w a * w a) (mem_univ a₀)]
    have hrest : 0 ≤ ∑ a ∈ univ.erase a₀, w a * w a :=
      sum_nonneg fun a ha => mul_self_nonneg (w a)
    nlinarith [mul_self_pos.mpr hwa₀]
  have hquad_neg :
      (∑ a, ∑ b, w a * w b * m (R a ∪ R b)) < 0 := by
    have hmatrix (a : G × T) :
        (∑ b, K a b * w b) = lam * w a := by
      have he := congrFun heigen_w a
      simpa only [Matrix.mulVec,Pi.smul_apply,smul_eq_mul] using he
    calc
      (∑ a, ∑ b, w a * w b * m (R a ∪ R b)) =
          ∑ a, w a * ∑ b, K a b * w b := by
        apply sum_congr rfl
        intro a ha
        change (∑ b, w a * w b * m (R a ∪ R b)) =
          w a * ∑ b, K a b * w b
        rw [mul_sum]
        apply sum_congr rfl
        intro b hb
        simp only [K]
        ring
      _ = ∑ a, w a * (lam * w a) := by
        apply sum_congr rfl
        intro a ha
        rw [hmatrix]
      _ = lam * ∑ a, w a * w a := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a ha
        ring
      _ < 0 := mul_neg_of_neg_of_pos hlam hsum_sq_pos
  have hRsmall : ∀ a : G × T, (R a).card ≤ d := by
    intro a
    change (rename a.1.1 (S a.2)).card ≤ d
    rw [rename_card]
    exact hS a.2
  let e : (G × T) ≃ Fin (Fintype.card (G × T)) :=
    Fintype.equivFin _
  let RF : Fin (Fintype.card (G × T)) → Finset (I × I) :=
    fun i => R (e.symm i)
  let wf : Fin (Fintype.card (G × T)) → ℝ :=
    fun i => w (e.symm i)
  have hRF : ∀ i, (RF i).card ≤ d := fun i => hRsmall (e.symm i)
  have hinvariantF :
      ∀ σ : Equiv.Perm I, σ ∈ G → (∀ a ∈ A, σ a = a) → ∀ U,
        (∑ i, wf i * m (U.image (σ.prodCongr σ) ∪ RF i)) =
          ∑ i, wf i * m (U ∪ RF i) := by
    intro σ hσG hσ U
    change (∑ i, wf i * m (rename σ U ∪ RF i)) =
      ∑ i, wf i * m (U ∪ RF i)
    change (∑ i, w (e.symm i) * m (rename σ U ∪ R (e.symm i))) =
      ∑ i, w (e.symm i) * m (U ∪ R (e.symm i))
    calc
      (∑ i, w (e.symm i) * m (rename σ U ∪ R (e.symm i))) =
          ∑ a, w a * m (rename σ U ∪ R a) :=
        Equiv.sum_comp e.symm
          (fun a : G × T => w a * m (rename σ U ∪ R a))
      _ = ∑ a, w a * m (U ∪ R a) := hinvariant σ hσG hσ U
      _ = ∑ i, w (e.symm i) * m (U ∪ R (e.symm i)) :=
        (Equiv.sum_comp e.symm
          (fun a : G × T => w a * m (U ∪ R a))).symm
  have hnonnegF := hrestricted (Fin (Fintype.card (G × T)))
    RF wf hRF A hA hinvariantF
  have hnonneg' : 0 ≤ ∑ a, ∑ b, w a * w b * m (R a ∪ R b) := by
    have heq :
        (∑ i, ∑ j, wf i * wf j * m (RF i ∪ RF j)) =
          ∑ a, ∑ b, w a * w b * m (R a ∪ R b) := by
      change (∑ i, ∑ j, w (e.symm i) * w (e.symm j) *
        m (R (e.symm i) ∪ R (e.symm j))) = _
      calc
        (∑ i, ∑ j, w (e.symm i) * w (e.symm j) *
            m (R (e.symm i) ∪ R (e.symm j))) =
            ∑ a, ∑ j, w a * w (e.symm j) * m (R a ∪ R (e.symm j)) := by
          exact Equiv.sum_comp e.symm
            (fun a : G × T =>
              ∑ j, w a * w (e.symm j) * m (R a ∪ R (e.symm j)))
        _ = ∑ a, ∑ b, w a * w b * m (R a ∪ R b) := by
          apply sum_congr rfl
          intro a ha
          exact Equiv.sum_comp e.symm
            (fun b : G × T => w a * w b * m (R a ∪ R b))
    rw [← heq]
    exact hnonnegF
  exact (not_lt_of_ge hnonneg') hquad_neg

/-- Full permutation invariance gives the full moment-matrix condition. -/
theorem psd_of_restricted (d : ℕ) (m : Finset (I × I) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm I) U,
      m (U.image (σ.prodCongr σ)) = m U)
    (hrestricted :
      ∀ (T : Type) [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ),
        (∀ i, (S i).card ≤ d) →
        ∀ (A : Finset I), A.card ≤ 2*d →
          (∀ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) → ∀ U,
            (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) =
              ∑ i, y i * m (U ∪ S i)) →
          0 ≤ ∑ i, ∑ j, y i * y j * m (S i ∪ S j)) :
    Localizing.PSD d m := by
  apply psd_of_subgroup (⊤ : Subgroup (Equiv.Perm I)) d m
  · intro σ _ U
    exact hperm σ U
  · intro T _ S y hS A hA hinvariant
    apply hrestricted T S y hS A hA
    intro σ hfix U
    exact hinvariant σ (by simp) hfix U

#print axioms psd_of_subgroup
#print axioms psd_of_restricted

end

end InvariantPSD
