import PairPriceCuts
import VariableRepairs

/-!
# A three-row price bound without a condition on local circuits

Use the alternating colors. Contract the pairs that split.
If no cut with two edges remains, one even set and its symmetric
difference with the alternate color supply the other two rows.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
open Chords
variable {U : I → I × Bool → 𝔽} {F : Finset (I × Bool)} {w : I × Bool → ℝ}
open scoped symmDiff
variable [DecidableEq J] {g : J → B × B} {S A : Finset J}
variable [Fintype B] [DecidableEq B] [Nonempty B]

/-- Lifts and connections suffice. The auxiliary graph can use a subset of the edges. -/
theorem variable_pair_price (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (hl : ∀ j, (g j).1 ≠ (g j).2)
    (h2 : ∀ f : B → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (univ.filter fun j => f (g j).1 ≠ f (g j).2).card)
    (h3 : ∀ f : B → Bool, (∃ a b, f a ≠ f b) →
      (∀ j ∈ A, f (g j).1 = f (g j).2) →
      3 ≤ (univ.filter fun j => f (g j).1 ≠ f (g j).2).card)
    (hc : ∀ T : Finset J, Connected g T →
      Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) F)
    (hx : ∀ S, EvenState g S → ∃ x, balanced R x ∧ ∀ j, j ∈ S ↔ x (u j) + x (v j) = 1)
    (ha : ∀ j, j ∈ A ↔ code U univ (R (u j)) + code U univ (R (v j)) = 1)
    (hb : let m (j) := min (w (u j)) (w (v j))
          6 * (∑ p ∈ F, w p) + 2 * ((∑ j ∈ A, m j) +
            (1 - 1 / (Fintype.card B : ℝ)) * ∑ j, if j ∈ A then 0 else m j) ≤ ∑ p, w p) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  let m (j) := min (w (u j)) (w (v j))
  have hm (j) : 0 ≤ m j := le_min (hw _) (hw _)
  obtain ⟨S,hS,hfee⟩ := three_fees hl h2 h3 hm
  obtain ⟨x,hx,hs⟩ := hx S hS
  let y (p) := code U univ (R p)
  have hy (p) : change R y p = 1 := alternate_change hU p
  have hy' : balanced R y := fun i => (hy _).trans (hy _).symm
  have hall : Connected g univ := by
    intro f hf a b
    by_contra hn
    have hh := h2 f ⟨a,b,hn⟩
    simp [fun e => hf e (mem_univ _)] at hh
  apply three_completions hr hU hw hall hc hx hy' (fun i => .inr (hy _)) hs ha
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfee (by norm_num : (0:ℝ) ≤ 2))).trans hb

omit [DecidableEq B] [Nonempty B] in
/-- The price condition is automatic for disjoint pairs and a free interior. -/
theorem pair_allowance (hw : ∀ p, 0 ≤ w p)
    (hi : Function.Injective u) (hj : Function.Injective v) (hap : ∀ e f, u e ≠ v f)
    (hz : ∀ p ∈ F, w p = 0) (A : Finset J) :
    let m (j) := min (w (u j)) (w (v j))
    6 * (∑ p ∈ F, w p) + 2 * ((∑ j ∈ A, m j) +
      (1 - 1 / (Fintype.card B : ℝ)) * ∑ j, if j ∈ A then 0 else m j) ≤ ∑ p, w p := by
  intro m
  have hm (j) : 0 ≤ m j := le_min (hw _) (hw _)
  have hs : (∑ j ∈ A, m j) + (∑ j, if j ∈ A then 0 else m j) = ∑ j, m j := by
    rw [← filter_univ_mem A,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : j ∈ A <;> simp [he]
  have hle : (1 - 1 / (Fintype.card B : ℝ)) * (∑ j, if j ∈ A then 0 else m j) ≤
      ∑ j, if j ∈ A then 0 else m j :=
    mul_le_of_le_one_left (sum_nonneg fun j _ => by split; exacts [le_rfl,hm j])
      (sub_le_self _ (by positivity))
  have hd : Disjoint (univ.image u) (univ.image v) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    obtain ⟨k,_,hk⟩ := mem_image.mp hq
    exact hap j k hk.symm
  have hb : 2 * (∑ j, m j) ≤ ∑ p, w p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.image u ∪ univ.image v)) fun _ _ _ => hw _)
    rw [sum_union hd,sum_image hi.injOn,sum_image hj.injOn,
      ← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [two_mul]
    exact add_le_add (min_le_left _ _) (min_le_right _ _)
  rw [sum_eq_zero hz,mul_zero,zero_add]
  linarith only [hle,hs,hb]

#print axioms variable_pair_price
#print axioms pair_allowance

end
end RailBridge.Pairs
