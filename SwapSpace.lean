import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# A dimension bound for two conjugate involutions

A vector with eigenvalue minus one splits into two parts.
Each part has eigenvalue plus one after a change of labels.
The subspace and its image have zero intersection.
-/

namespace EvenMoves
open Module

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℝ E]
    (ρ : G →* Module.End ℝ E)

theorem act_mul (g h : G) (x : E) : ρ (g*h) x = ρ g (ρ h x) := by rw [map_mul]; rfl

theorem act_cancel (g : G) (x : E) : ρ g (ρ g⁻¹ x) = x := by
  rw [← act_mul,mul_inv_cancel,map_one,Module.End.one_apply]

/-- A subspace with opposite eigenvalues before and after the change of labels. -/
def slice (U : Submodule ℝ E) (g h : G) : Submodule ℝ E where
  carrier := {x | x ∈ U ∧ ρ g x = -x ∧ ρ g (ρ h x) = ρ h x}
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨U.add_mem hx hy,by rw [map_add,hx',hy',neg_add],by rw [map_add,map_add,hx'',hy'']⟩
  zero_mem' := ⟨U.zero_mem,by simp,by simp⟩
  smul_mem' := by
    rintro t x ⟨hx,hx',hx''⟩
    exact ⟨U.smul_mem t hx,by rw [map_smul,hx',smul_neg],by rw [map_smul,map_smul,hx'']⟩

theorem half_dimension [FiniteDimensional ℝ E] (U : Submodule ℝ E) (g h : G)
    (hh : ∀ x ∈ U, ρ h x ∈ U) :
    2 * finrank ℝ (slice ρ U g h) ≤ finrank ℝ U := by
  let T := slice ρ U g h
  let F : T × T →ₗ[ℝ] U := {
    toFun := fun p => ⟨p.1.val + ρ h p.2.val,U.add_mem p.1.property.1 (hh _ p.2.property.1)⟩
    map_add' := by
      intro p q
      apply Subtype.ext
      simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
      abel
    map_smul' := by
      intro t p
      apply Subtype.ext
      simp [smul_add] }
  have hi : Function.Injective F := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply eq_bot_iff.mpr
    rintro ⟨x,y⟩ hp
    have he : x.val + ρ h y.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hp : F (x,y) = 0)
    have he' := congrArg (ρ g) he
    rw [map_add,x.property.2.1,y.property.2.2,map_zero] at he'
    have hz : (2:ℝ) • x.val = 0 := by
      rw [two_smul]
      calc
        _ = (x.val + ρ h y.val) - (-x.val + ρ h y.val) := by abel
        _ = 0 := by rw [he,he',sub_zero]
    have hx := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [hx,zero_add] at he
    have hy := congrArg (ρ h⁻¹) he
    rw [← act_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at hy
    exact (Submodule.mem_bot ℝ).mpr (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
  simpa only [T,finrank_prod,two_mul] using LinearMap.finrank_le_finrank_of_injective hi

private theorem slice_add {U : Submodule ℝ E} {g h : G} {x : E}
    (hx : x ∈ U) (hg : ρ g x = -x)
    (hinv : ∀ z ∈ U, ρ (h⁻¹*g*h) z ∈ U)
    (hgg : g*g = 1) (hcomm : Commute g (h⁻¹*g*h)) :
    x + ρ (h⁻¹*g*h) x ∈ slice ρ U g h := by
  refine ⟨U.add_mem hx (hinv _ hx),?_,?_⟩
  · rw [map_add,← act_mul,hcomm.eq,act_mul,hg,map_neg,neg_add]
  · have he : h * (h⁻¹*g*h) = g*h := by group
    rw [map_add,← act_mul ρ h,he,act_mul,map_add,← act_mul ρ g g,hgg,map_one,
      Module.End.one_apply,add_comm]

theorem slice_outside {U W : Submodule ℝ E} {g h : G} {x : E}
    (hx : x ∈ U) (hg : ρ g x = -x) (hw : x ∉ W)
    (hinv : ∀ j, j = h ∨ j = h⁻¹ → ∀ z ∈ U, ρ (j⁻¹*g*j) z ∈ U)
    (hgg : g*g = 1) (hc : (h*g*h⁻¹)*(h⁻¹*g*h) = g) :
    ∃ j, (j = h ∨ j = h⁻¹) ∧ ¬slice ρ U g j ≤ W := by
  let b := h*g*h⁻¹
  let c := h⁻¹*g*h
  have hb : b*b = 1 := by
    calc
      _ = h*(g*g)*h⁻¹ := by unfold b; group
      _ = 1 := by simp [hgg]
  have hbc : b*g = c := by rw [← hc]; change b * (b*c) = c; rw [← mul_assoc,hb,one_mul]
  have hcc : c*c = 1 := by
    calc
      _ = h⁻¹*(g*g)*h := by unfold c; group
      _ = 1 := by simp [hgg]
  have hgc : g*c = b := by rw [← hc]; change b*c*c = b; rw [mul_assoc,hcc,mul_one]
  have hgb : g*b = c := by
    calc
      _ = g*(g*c) := by rw [hgc]
      _ = c := by rw [← mul_assoc,hgg,one_mul]
  have hcg : c*g = b := by
    calc
      _ = b*g*g := by rw [hbc]
      _ = b := by rw [mul_assoc,hgg,mul_one]
  have h₁ := slice_add ρ hx hg (hinv h (.inl rfl)) hgg (show Commute g c from hgc.trans hcg.symm)
  have h₂ := slice_add ρ hx hg (hinv h⁻¹ (.inr rfl)) hgg
    (by rw [inv_inv]; exact show Commute g b from hgb.trans hbc.symm)
  by_cases h₃ : slice ρ U g h ≤ W
  · refine ⟨h⁻¹,.inr rfl,fun h₄ => hw ?_⟩
    have hc' : ρ c x = -(ρ b x) := by rw [← hbc,act_mul,hg,map_neg]
    rw [inv_inv] at h₂
    have hm : (x + ρ c x) + (x + ρ b x) ∈ W := W.add_mem (h₃ h₁) (h₄ h₂)
    rw [hc',add_add_add_comm,neg_add_cancel,add_zero,← two_smul ℝ] at hm
    simpa [smul_smul] using W.smul_mem ((2:ℝ)⁻¹) hm
  exact ⟨h,.inl rfl,h₃⟩

#print axioms half_dimension
#print axioms slice_outside
end EvenMoves
