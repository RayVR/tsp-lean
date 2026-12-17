import OrbitCone

namespace ConePenalty
open Finset EqualityOrbit
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- A valid linear inequality on a face is a nonnegative sum of the initial slacks
plus a multiple of the face equation. -/
theorem certificate (B : Finset ((ι → ℝ) →ₗ[ℝ] ℝ)) (c p : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ f ∈ B, 0 ≤ f x) → p x = 0 → 0 ≤ c x) :
    ∃ (y : ℝ) (w : B → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ x, c x + y * p x = ∑ i : B, w i * i.val x := by
  classical
  let row (f : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) := f (Pi.single i 1)
  have hr (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : row f ⬝ᵥ x = f x := by
    conv_rhs => rw [← univ_sum_single x, map_sum]
    apply sum_congr rfl
    intro i _
    have he : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      rw [← Pi.single_smul',smul_eq_mul,mul_one]
    rw [he,map_smul,smul_eq_mul,mul_comm]
  let A : Matrix Unit ι ℝ := Matrix.of fun _ => row p
  let D : Matrix ι B ℝ := Matrix.of fun i j => row j.val i
  obtain ⟨y,w,z,hw,hz,hD,_,he⟩ := OrbitCone.exists_minimax_witnesses A (row c) D
  have hpz : p z = 0 := (hr p z).symm.trans (congrFun hz ())
  have hcz : row c ⬝ᵥ z ≤ 0 := by
    rw [hr,← neg_nonneg,← map_neg]
    apply h (-z) _ (by rw [map_neg,hpz,neg_zero])
    intro f hf
    rw [map_neg,neg_nonneg,← hr]
    exact hD ⟨f,hf⟩
  have hid : reweight A (row c) y = D *ᵥ w :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (he.trans_le hcz) (norm_nonneg _)))
  refine ⟨y (),w,hw,?_⟩
  intro x
  have heq := congrArg (fun v => v ⬝ᵥ x) hid
  change reweight A (row c) y ⬝ᵥ x = D *ᵥ w ⬝ᵥ x at heq
  rw [obj_reweight A _ _ _ _ rfl,hr] at heq
  have ha : y ⬝ᵥ (A *ᵥ x) = y () * p x := by
    rw [dotProduct,Fintype.sum_unique,← hr p x]
    rfl
  have hd : D *ᵥ w ⬝ᵥ x = w ⬝ᵥ (Dᵀ *ᵥ x) := by
    simpa using dotProduct_transpose_mulVec Dᵀ w x
  rw [ha,hd] at heq
  exact heq.trans (sum_congr rfl fun i _ => congrArg (w i * ·) (hr i.val x))

/-- A finite positive price enforces the face at equality. -/
theorem exact_price (B : Finset ((ι → ℝ) →ₗ[ℝ] ℝ)) (c p : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ f ∈ B, 0 ≤ f x) → p x = 0 → 0 ≤ c x) :
    ∃ L : ℝ, 0 < L ∧ ∀ P, L ≤ P → ∀ x, (∀ f ∈ B, 0 ≤ f x) → 0 ≤ p x →
      0 ≤ c x + P * p x ∧ (c x + P * p x = 0 → p x = 0) := by
  obtain ⟨y,w,hw,he⟩ := certificate B c p h
  refine ⟨max y 0 + 1,by positivity,?_⟩
  intro P hP x hx hp
  have hy : y < P := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_left _ _) one_pos) hP
  have hb : 0 ≤ c x + y * p x := by
    rw [he]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (hx i.val i.property)
  refine ⟨hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right hy.le hp) _),?_⟩
  intro hz
  by_contra hn
  have hgt := mul_lt_mul_of_pos_right hy (lt_of_le_of_ne hp (Ne.symm hn))
  linarith

#print axioms certificate
#print axioms exact_price

end ConePenalty
