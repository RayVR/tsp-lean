import ThreePairedRows
import CheaperColor

/-!
# Price of a family of pairs on one circuit

Each choice of one edge per pair connects the graph with a fixed set F.
The price of F need not be zero. The two opposite colors together need
one copy of each missing connector from F and one repair per unsplit pair.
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

/-- The fixed set and one edge from each pair suffice for connectivity. -/
def Connects (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) (F : Finset (I × Bool)) : Prop :=
  ∀ A : Finset (I × Bool), F ⊆ A → (∀ j, u j ∈ A ∨ v j ∈ A) → Connected (edge R) A

def changes (R : Equiv.Perm (I × Bool)) (x : I × Bool → 𝔽) : Finset I :=
  univ.filter fun i => change R x (i,false) = 1

private theorem fixed_sign (hr : Single R) (hU : Columns R U) {x : I × Bool → 𝔽}
    (hx : balanced R x) (p q : I × Bool) :
    x p + code U (changes R x) (R p) = x q + code U (changes R x) (R q) := by
  refine hr.constant (fun a => x a + code U (changes R x) (R a)) (fun a => ?_) p q
  have hc := code_step hU (changes R x) (R a)
  have he (t : I × Bool) : change R x t = if t.1 ∈ changes R x then 1 else 0 := by
    have bit (z : 𝔽) : z = if z = 1 then 1 else 0 := by revert z; decide
    rcases t with ⟨i,_|_⟩ <;> simp only [changes,mem_filter,mem_univ,true_and,hx i] <;> exact bit _
  rw [← he (R a)] at hc
  simp only [change,Equiv.symm_apply_apply] at hc
  change (x (R a) + _) - (x a + _) = 0
  rw [add_sub_add_comm,hc]
  exact (show ∀ r s : 𝔽, r - s + (r+s) = 0 by decide) _ _

private theorem patch (hr : Single R) (hw : ∀ p, 0 ≤ w p)
    (h : Connects R u v F) (c : I × Bool → 𝔽) (t : 𝔽) :
    fee (edge R) w (univ.filter fun p => c p = t) ≤
    (∑ p ∈ F, if c p ≠ t then w p else 0) +
    ∑ j, if c (u j) ≠ t ∧ c (v j) ≠ t then min (w (u j)) (w (v j)) else 0 := by
  let a (j) := if w (u j) ≤ w (v j) then u j else v j
  let M := univ.filter fun j => c (u j) ≠ t ∧ c (v j) ≠ t
  let G := F.filter fun p => c p ≠ t
  let X := univ.filter fun p => c p = t
  have hc : Connected (edge R) (X ∪ (G ∪ M.image a)) := by
    apply h
    · intro p hp
      by_cases hp' : c p = t
      · exact mem_union_left _ (by simp [X,hp'])
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hp'⟩))
    intro j
    by_cases hu : c (u j) = t
    · exact .inl (mem_union_left _ (by simp [X,hu]))
    by_cases hv : c (v j) = t
    · exact .inr (mem_union_left _ (by simp [X,hv]))
    have hm : a j ∈ X ∪ (G ∪ M.image a) :=
      mem_union_right _ (mem_union_right _ (mem_image_of_mem a
        (mem_filter.mpr ⟨mem_univ _,hu,hv⟩)))
    unfold a at hm
    split at hm
    · exact .inl hm
    exact .inr hm
  apply (fee_le hr.connected hc).trans
  have hp : (∑ p ∈ G ∪ M.image a, w p) ≤ (∑ p ∈ G, w p) + ∑ p ∈ M.image a, w p :=
    (le_add_of_nonneg_right (sum_nonneg (s := G ∩ M.image a) fun p _ => hw p)).trans_eq
      sum_union_inter
  have ha (j) : w (a j) = min (w (u j)) (w (v j)) := by
    unfold a
    split
    · exact (min_eq_left ‹_›).symm
    exact (min_eq_right (le_of_not_ge ‹_›)).symm
  apply hp.trans
  rw [show ∑ p ∈ G, w p = ∑ p ∈ F, if c p ≠ t then w p else 0 from sum_filter _ _]
  refine add_le_add le_rfl ((sum_image_le_of_nonneg fun p _ => hw p).trans_eq ?_)
  simp only [ha,M,sum_filter]

/-- Both repaired colors together pay a single minimum for each unsplit pair
in the sum of the two connection costs. -/
theorem cheaper_pair_bound (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (h : Connects R u v F) {x : I × Bool → 𝔽} (hx : balanced R x) :
    cheaper R U w (changes R x) ≤ (∑ p, w p) / 2 + (∑ p ∈ F, w p) +
      ∑ j, if x (u j) + x (v j) = 0 then min (w (u j)) (w (v j)) else 0 := by
  let D := changes R x
  let c (p) := code U D (R p)
  have hi : (∑ p ∈ part R (code U D) 0, w p) + (∑ p ∈ part R (code U D) 1, w p) =
      ∑ p, w p := by
    simp only [part,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) (code U D (R p)) with e|e <;> simp [e]
  have hf : (∑ p ∈ F, if c p ≠ 0 then w p else 0) +
      (∑ p ∈ F, if c p ≠ 1 then w p else 0) = ∑ p ∈ F, w p := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) (c p) with e|e <;> simp [e]
  let m (j) := min (w (u j)) (w (v j))
  have hm : (∑ j, if c (u j) ≠ 0 ∧ c (v j) ≠ 0 then m j else 0) +
      (∑ j, if c (u j) ≠ 1 ∧ c (v j) ≠ 1 then m j else 0) =
      ∑ j, if x (u j) + x (v j) = 0 then m j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have cond (a b r s : 𝔽) : a + r = b + s → (a + b = 0 ↔ r = s) := by
      revert a b r s; decide
    simp only [cond _ _ (c (u j)) (c (v j)) (fixed_sign hr hU hx _ _)]
    have split (z : 𝔽) : z = 0 ∨ z = 1 := by revert z; decide
    rcases split (c (u j)) with a|a <;> rcases split (c (v j)) with b|b <;> simp [a,b]
  have hs : fee (edge R) w (part R (code U D) 0) + fee (edge R) w (part R (code U D) 1) ≤
      (∑ p ∈ F, w p) + (∑ j, if x (u j) + x (v j) = 0 then m j else 0) := by
    rw [← hf,← hm,add_add_add_comm]
    exact add_le_add (patch hr hw h c 0) (patch hr hw h c 1)
  change min (switchCost R U w D 0) (switchCost R U w D 1) ≤ _
  have h0 := min_le_left (switchCost R U w D 0) (switchCost R U w D 1)
  have h1 := min_le_right (switchCost R U w D 0) (switchCost R U w D 1)
  dsimp only [switchCost] at h0 h1 ⊢
  unfold m at hs
  linarith only [h0,h1,hi,hs]

#print axioms cheaper_pair_bound

end
end RailBridge.Pairs
