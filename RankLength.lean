import TourTensor
import Mathlib.Data.Matrix.Rank

/-!
# Matrix rank as a binary length

Rank is subadditive. The target contains an identity submatrix on all
nonroot cities. Each step between two different cities has rank one.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {I V : Type} [Fintype V]

private theorem rank_sum (A B : Matrix I V 𝔽) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,rfl⟩

/-- View a binary vector on a product as a matrix. -/
def matrixOf (z : I × V → 𝔽) : Matrix I V 𝔽 := Matrix.of fun i v => z (i,v)

/-- Matrix rank gives a group seminorm. -/
def rankLength (I V : Type) [Fintype V] :
    AddGroupSeminorm (I × V → 𝔽) where
  toFun z := (matrixOf z).rank
  map_zero' := by
    change ((0 : Matrix I V 𝔽).rank : ℝ) = 0
    simp
  add_le' x y := by
    change (((matrixOf x + matrixOf y).rank : ℕ) : ℝ) ≤ _
    exact_mod_cast rank_sum (matrixOf x) (matrixOf y)
  neg' x := by rw [neg_eq_of_add_eq_zero_right (twice x)]

/-- A decomposable binary matrix. -/
def outer (a : I → 𝔽) (b : V → 𝔽) (j : I × V) : 𝔽 := a j.1 * b j.2

theorem rank_outer (a : I → 𝔽) (b : V → 𝔽) :
    rankLength I V (outer a b) ≤ 1 := by
  let A : Matrix I Unit 𝔽 := Matrix.of fun i _ => a i
  let B : Matrix Unit V 𝔽 := Matrix.of fun _ v => b v
  have he : matrixOf (outer a b) = A * B := by
    ext i v
    simp [A,B,Matrix.mul_apply,matrixOf,outer]
  change ((matrixOf (outer a b)).rank : ℝ) ≤ 1
  rw [he]
  have ht := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simp only [Fintype.card_unit] at ht
  exact_mod_cast ht

private theorem rank_sub {J K : Type} [Fintype K] (A : Matrix I V 𝔽)
    (u : J → I) (v : K → V) : (A.submatrix u v).rank ≤ A.rank := by
  rw [← Matrix.cRank_toNat_eq_rank,← Matrix.cRank_toNat_eq_rank]
  exact Cardinal.toNat_le_toNat (A.cRank_submatrix_le u v)
    (lt_of_le_of_lt A.cRank_le_card_width (Cardinal.nat_lt_aleph0 _))

variable [DecidableEq V]

theorem rank_target (r : V) :
    (Fintype.card V : ℝ) - 1 ≤ rankLength (Option V) V (target r) := by
  let U := {v : V // v ≠ r}
  let f (i : U) : Option V := some i.val
  let g (j : U) := j.val
  let A := matrixOf (target r)
  have he : A.submatrix f g = (1 : Matrix U U 𝔽) := by
    ext i j
    simp [A,f,g,matrixOf,target_value,demand,Matrix.one_apply,j.property,eq_comm]
    exact if_congr Subtype.val_inj rfl rfl
  have ht := rank_sub A f g
  rw [he,Matrix.rank_one] at ht
  have hcard : Fintype.card U = Fintype.card V - 1 := by
    simp [U]
  rw [hcard] at ht
  change (Fintype.card V : ℝ) - 1 ≤ (A.rank : ℝ)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show Fintype.card V ≤ A.rank + 1 by omega)

private theorem rank_step_lower {u v : V} (h : u ≠ v) (a : V → 𝔽) :
    1 ≤ rankLength (Option V) V (block V u a + block V v a) := by
  let A := matrixOf (block V u a + block V v a)
  have he : A.submatrix (fun _ : Unit => none) (fun _ : Unit => u) = (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    change ((if u = u then (1 : 𝔽) else 0) + if u = v then (1 : 𝔽) else 0) = _
    simp [h,Matrix.one_apply]
  have ht := rank_sub A (fun _ : Unit => none) (fun _ : Unit => u)
  rw [he,Matrix.rank_one,Fintype.card_unit] at ht
  change 1 ≤ (A.rank : ℝ)
  exact_mod_cast ht

theorem rank_step {u v : V} (h : u ≠ v) (a : V → 𝔽) :
    rankLength (Option V) V (block V u a + block V v a) = 1 := by
  have he : block V u a + block V v a = outer (fun i => i.elim 1 a)
      (fun x => (if x = u then 1 else 0) + if x = v then 1 else 0) := by
    funext ⟨i,j⟩
    change (if j = u then i.elim 1 a else 0) + (if j = v then i.elim 1 a else 0) = _
    simp [outer,mul_add,mul_ite]
  exact le_antisymm (by rw [he]; apply rank_outer) (rank_step_lower h a)

#print axioms rank_target
#print axioms rank_step

end
end RailBridge.Transport
