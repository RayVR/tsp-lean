import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The projection onto the column space of a real matrix

The edges index the rows. A change to row i gives a determinant ratio
in terms of diagonal entry i of the projection.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix
noncomputable section

variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {A : Matrix E J ℝ}

/-- The orthogonal projection onto the column space for full column rank. -/
def columnProjection (A : Matrix E J ℝ) : Matrix E E ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

omit [DecidableEq J] in
theorem gram_positive (h : ∀ x, A *ᵥ x = 0 → x = 0) : (Aᵀ * A).PosDef := by
  constructor
  · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_transpose]
  intro x hx
  rw [← mulVec_mulVec,dotProduct_mulVec,star_trivial,vecMul_transpose]
  obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := by
    by_contra! he
    exact hx (h x (funext he))
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

theorem column_symmetric (A : Matrix E J ℝ) :
    (columnProjection A)ᵀ = columnProjection A := by
  rw [columnProjection,transpose_mul,transpose_mul,transpose_transpose,
    transpose_nonsing_inv,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem column_fix (h : 0 < (Aᵀ * A).det) : columnProjection A * A = A := by
  rw [columnProjection,Matrix.mul_assoc,Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne'),Matrix.mul_one]

theorem column_square (h : 0 < (Aᵀ * A).det) :
    columnProjection A * columnProjection A = columnProjection A := by
  conv_lhs => rhs; rw [columnProjection]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,column_fix h]
  rfl

theorem trace_column (h : 0 < (Aᵀ * A).det) :
    (columnProjection A).trace = Fintype.card J := by
  rw [columnProjection,trace_mul_cycle,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne'),trace_one]

theorem row_sum_square (h : 0 < (Aᵀ * A).det) (i : E) :
    ∑ j, columnProjection A i j ^ 2 = columnProjection A i i := by
  have he := congrArg (fun M : Matrix E E ℝ => M i i) (column_square h)
  change (columnProjection A * columnProjection A) i i = _ at he
  rw [mul_apply] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  have he' : columnProjection A j i = columnProjection A i j :=
    congrArg (fun M : Matrix E E ℝ => M i j) (column_symmetric A)
  rw [he',sq]

theorem column_diag_bounds (h : 0 < (Aᵀ * A).det) (i : E) :
    0 ≤ columnProjection A i i ∧ columnProjection A i i ≤ 1 := by
  have hi : columnProjection A i i ^ 2 ≤ columnProjection A i i :=
    (single_le_sum (f := fun j => columnProjection A i j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans_eq (row_sum_square h i)
  constructor <;> nlinarith

/-- Multiply one row by a real number. -/
def scaleRow [DecidableEq E] (i : E) (s : ℝ) (A : Matrix E J ℝ) : Matrix E J ℝ :=
  Matrix.of fun e j => if e = i then s * A e j else A e j

variable [DecidableEq E]

omit [Fintype J] [DecidableEq J] in
private theorem scale_gram (i : E) (s : ℝ) (A : Matrix E J ℝ) :
    (scaleRow i s A)ᵀ * scaleRow i s A =
      Aᵀ * A + replicateCol Unit (A i) * replicateRow Unit (fun k => (s^2 - 1) * A i k) := by
  ext j k
  simp only [add_apply,mul_apply,transpose_apply,replicateCol_apply,replicateRow_apply,
    Fintype.sum_unique]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun e => A e j * A e k) (mem_univ i)]
  have he : ∑ e ∈ univ.erase i, scaleRow i s A e j * scaleRow i s A e k =
      ∑ e ∈ univ.erase i, A e j * A e k := by
    exact sum_congr rfl fun e he => by simp [scaleRow,(mem_erase.mp he).1]
  rw [he]
  simp only [scaleRow,of_apply,if_true]
  ring

/-- Exact determinant ratio for a change of one row. -/
theorem scaled_det (h : 0 < (Aᵀ * A).det) (i : E) (s : ℝ) :
    ((scaleRow i s A)ᵀ * scaleRow i s A).det =
      (Aᵀ * A).det * (1 + (s^2 - 1) * columnProjection A i i) := by
  rw [scale_gram,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.ne'),
    det_unique (n := Unit),add_apply,one_apply_eq]
  congr 2
  simp only [columnProjection,mul_apply,transpose_apply,replicateRow_apply,replicateCol_apply,
    Finset.mul_sum,← mul_assoc]

/-- Keep the specified rows. Give each other row value zero. -/
def keepRows (S : Finset E) (A : Matrix E J ℝ) : Matrix E J ℝ :=
  Matrix.of fun e j => if e ∈ S then A e j else 0

omit [Fintype J] [DecidableEq J] in
theorem keep_univ (A : Matrix E J ℝ) : keepRows univ A = A := by
  ext
  simp [keepRows]

omit [Fintype E] [Fintype J] [DecidableEq J] in
theorem keep_scale (S : Finset E) (A : Matrix E J ℝ) (i : E) (s : ℝ) :
    keepRows S (scaleRow i s A) =
    if i ∈ S then scaleRow i s (keepRows S A) else keepRows S A := by
  ext e j
  by_cases hi : i ∈ S <;> by_cases he : e = i <;> simp [he,hi,keepRows,scaleRow]

omit [Fintype E] [DecidableEq J] in
theorem scale_inj (h : ∀ x, A *ᵥ x = 0 → x = 0) (i : E) {s : ℝ} (hs : 0 < s) :
    ∀ x, scaleRow i s A *ᵥ x = 0 → x = 0 := by
  intro x hx
  apply h
  funext e
  have he := congrFun hx e
  by_cases hei : e = i
  · simpa [scaleRow,mulVec,dotProduct,hei,mul_assoc,← Finset.mul_sum,hs.ne'] using he
  simpa [scaleRow,mulVec,dotProduct,hei] using he

omit [Fintype E] [DecidableEq J] in
theorem keep_inj {S : Finset E} (h : ∀ x, keepRows S A *ᵥ x = 0 → x = 0)
    {T : Finset E} (hst : S ⊆ T) : ∀ x, keepRows T A *ᵥ x = 0 → x = 0 := by
  intro x hx
  apply h
  funext e
  by_cases he : e ∈ S
  · simpa [keepRows,dotProduct,mulVec,he,hst he] using congrFun hx e
  simp [keepRows,mulVec,dotProduct,he]

theorem keep_det_le {S : Finset E} (h : ∀ x, keepRows S A *ᵥ x = 0 → x = 0) :
    ((keepRows S A)ᵀ * keepRows S A).det ≤ (Aᵀ * A).det := by
  suffices ∀ T : Finset E, ((keepRows S A)ᵀ * keepRows S A).det ≤
      ((keepRows (S ∪ T) A)ᵀ * keepRows (S ∪ T) A).det by
    simpa only [union_eq_right.mpr (subset_univ S),keep_univ] using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T _ ih =>
    rw [union_insert]
    by_cases hi : i ∈ S ∪ T
    · rwa [insert_eq_of_mem hi]
    refine ih.trans ?_
    have hp := (gram_positive (keep_inj h
      ((subset_union_left (s₁ := S) (s₂ := T)).trans (subset_insert i _)))).det_pos
    have he : keepRows (S ∪ T) A = scaleRow i 0 (keepRows (insert i (S ∪ T)) A) := by
      ext d j
      by_cases hdi : d = i
      · subst d
        simp only [keepRows,scaleRow,of_apply,hi,if_false,if_true,zero_mul]
      simp [keepRows,scaleRow,hdi]
    rw [he,scaled_det hp]
    apply mul_le_of_le_one_right hp.le
    linarith [(column_diag_bounds hp i).1]

#print axioms scaled_det
#print axioms keep_det_le

end
end RailBridge.Paired
