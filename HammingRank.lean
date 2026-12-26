import HammingTargets
import RankLength

/-!
# The scope of the comparison on matrix rank

A Hamming length bounded by one on each decomposable matrix is at most
four everywhere. In contrast, for matrix rank the step constraints alone
permit a Hamming length that preserves the full target.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open scoped BigOperators
variable {I V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem rectangle (a u : I → 𝔽) (b v : V → 𝔽) :
    outer a b + outer (a + u) b + (outer a (b + v) + outer (a + u) (b + v)) =
      outer u v := by
  funext x
  simp only [outer,Pi.add_apply,add_mul,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  ring_nf
  simp [show (2 : 𝔽) = 0 by decide]

private theorem active (q : (I × V → 𝔽) →+ 𝔽) {z} (h : q z ≠ 0) :
    ∃ u v, q (outer u v) ≠ 0 := by
  let u (j : V) (i : I) := z (i,j)
  let v (j k : V) : 𝔽 := if k = j then 1 else 0
  have he : z = ∑ j, outer (u j) (v j) := by
    funext ⟨i,j⟩
    simp [sum_apply,outer,u,v,mul_ite]
  by_contra! hn
  apply h
  rw [he,map_sum]
  exact sum_eq_zero fun j _ => hn _ _

variable [Fintype I] [DecidableEq I]

private theorem four_corners (q : (I × V → 𝔽) →+ 𝔽) (z : I × V → 𝔽) :
    bit (q z) ≤ 4 * 𝔼 p : (I → 𝔽) × (V → 𝔽), bit (q (outer p.1 p.2)) := by
  by_cases h : q z = 0
  · rw [h,show bit 0 = 0 by simp [bit]]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => bit_nonneg _)
  obtain ⟨u,v,huv⟩ := active q h
  let f (p : (I → 𝔽) × (V → 𝔽)) := bit (q (outer p.1 p.2))
  have ht (p : (I → 𝔽) × (V → 𝔽)) :
      bit (q z) ≤ f p + f (p + (u,0)) + (f (p + (0,v)) + f (p + (u,v))) := by
    have he : bit (q z) = bit (q (outer u v)) := by simp [bit,h,huv]
    rw [he,← rectangle p.1 u p.2 v,map_add,map_add,map_add]
    simp only [f,Prod.fst_add,Prod.snd_add,add_zero]
    exact (bit_add _ _).trans (add_le_add (bit_add _ _) (bit_add _ _))
  have hh := le_expect univ_nonempty fun p _ => ht p
  have hs (t) : (𝔼 p, f (p + t)) = 𝔼 p, f p :=
    Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [expect_add_distrib,hs] at hh
  change bit (q z) ≤ 4 * 𝔼 p, f p
  linarith only [hh]

/-- A uniform bound on rank-one inputs bounds the length of every matrix. -/
theorem Hamming.outer_bound {L : AddGroupSeminorm (I × V → 𝔽)} (h : Hamming L)
    (hb : ∀ a b, L (outer a b) ≤ 1) (z) : L z ≤ 4 := by
  obtain ⟨K,hK,w,q,hw,he⟩ := h
  have ha : (𝔼 p : (I → 𝔽) × (V → 𝔽), L (outer p.1 p.2)) ≤ 1 :=
    expect_le univ_nonempty fun p _ => hb _ _
  have h4 := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 4 by norm_num)
  rw [mul_one] at h4
  apply le_trans _ h4
  simp only [he,expect_sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_expect,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (four_corners (q k) z) (hw k)

#print axioms Hamming.outer_bound

/-- Pointwise domination by rank cannot keep three quarters from seven cities on. -/
theorem no_global_domination (r : V) (hn : 7 ≤ Fintype.card V)
    {H : AddGroupSeminorm (Option V × V → 𝔽)} (h : Hamming H)
    (hpt : ∀ y, H y ≤ rankLength (Option V) V y) :
    (4/3) * H (target r) < rankLength (Option V) V (target r) := by
  have hu := h.outer_bound (fun a b => (hpt _).trans (rank_outer a b)) (target r)
  have hn' : (7 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith only [hu,hn',rank_target r]

/-- Step constraints allow a full comparison on the same rank example. -/
theorem rank_comparison [Nontrivial V] (r : V) :
    ∃ H : AddGroupSeminorm (Option V × V → 𝔽), Hamming H ∧
      Short (distance (rankLength (Option V) V) (block V)) H (block V) ∧
      H (target r) = Fintype.card V ∧ rankLength (Option V) V (target r) ≤ H (target r) := by
  let L := rankLength (Option V) V
  let c := distance L (block V)
  obtain ⟨H,x,hh,hs,hx,he⟩ := exact_hamming r (distance_symm L (block V)) (distance_self _ _)
    (distance_nonneg _ _) (distance_triangle _ _)
  have hc : FractionalCuts.objective c x = Fintype.card V := by
    have hb (i j : V) : c i j * x i j = (↑(1 : ℕ) : ℝ) * x i j := by
      by_cases hij : i = j
      · subst i
        simp [hx.diag_zero]
      simp only [c,distance,L,rank_step hij,Fintype.expect_const,Nat.cast_one]
    simpa only [FractionalCuts.objective,hb,Nat.cast_one,one_mul] using HalfCuts.objective_const hx 1
  have heq := he.trans hc
  refine ⟨H,hh,hs,heq,?_⟩
  rw [heq]
  change ((matrixOf (target r)).rank : ℝ) ≤ _
  exact_mod_cast (matrixOf (target r)).rank_le_card_width

#print axioms no_global_domination
#print axioms rank_comparison

end
end RailBridge.Transport
