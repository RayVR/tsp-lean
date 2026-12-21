import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# A dimension bound from the parity of the parts

The matrix has one diagonal entry for each part.
The entry is its cardinality modulo two. The radical is supported on the even parts.
-/

namespace RailBridge.PairRank
open Module Finset
noncomputable section

variable {I : Type} [Fintype I]

private def diag (z : I → ZMod 2) : LinearMap.BilinForm (ZMod 2) (I → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun a b => ∑ i, z i * (a i * b i))
    (by intros; simp [add_mul,mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

private theorem radical (z : I → ZMod 2) :
    finrank (ZMod 2) ((diag z).orthogonal ⊤) ≤ (univ.filter fun i => z i = 0).card := by
  classical
  let E := univ.filter fun i => z i = 0
  let L : (diag z).orthogonal ⊤ →ₗ[ZMod 2] (↥E → ZMod 2) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz (x : (diag z).orthogonal ⊤) (i : I) (hi : z i ≠ 0) : x.val i = 0 := by
    have h := LinearMap.BilinForm.mem_orthogonal_iff.mp x.property
      (fun j => if i = j then 1 else 0) Submodule.mem_top
    change ∑ j, z j * ((if i = j then 1 else 0) * x.val j) = 0 at h
    simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero, sum_ite_eq, mem_univ,if_true] at h
    exact (mul_eq_zero.mp h).resolve_left hi
  have hL : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : z i = 0
    · exact congrFun h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · rw [hz x i hi,hz y i hi]
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hL

theorem isotropic_bound (z : I → ZMod 2) (W : Submodule (ZMod 2) (I → ZMod 2))
    (hw : ∀ a ∈ W, ∀ b ∈ W, (∑ i, z i * (a i * b i)) = 0) :
    2 * finrank (ZMod 2) W ≤ Fintype.card I + (univ.filter fun i => z i = 0).card := by
  have h : (diag z).IsSymm := by
    intro x y
    change ∑ i, z i * (x i * y i) = ∑ i, z i * (y i * x i)
    apply sum_congr rfl
    intros
    ring
  have hle : W ≤ (diag z).orthogonal W :=
    fun b hb => LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun a ha => hw a ha b hb)
  have eq := LinearMap.BilinForm.finrank_add_finrank_orthogonal h.isRefl W
  rw [finrank_pi] at eq
  have h₁ := Submodule.finrank_mono hle
  have h₂ := (Submodule.finrank_mono
    (inf_le_right : W ⊓ (diag z).orthogonal ⊤ ≤ (diag z).orthogonal ⊤)).trans (radical z)
  omega

#print axioms isotropic_bound
end
end RailBridge.PairRank
