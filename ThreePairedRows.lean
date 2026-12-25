import LocalDensity
import SparsePairChanges
import Mathlib.Data.Fin.VecNotation

/-!
# Three rows for pairs of edges

Prescribe a two-bit flow on the graph of groups without zero values.
When the visits give one local circuit in each group, the two bits lift
to two edge sets. Their sum modulo two gives a third set.
Each vertex changes color in two sets. Each pair splits in two sets.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}

def PlaneFlow (R : Equiv.Perm (I × Bool)) (u : J → I × Bool) (site : I → B) : Prop :=
  ∃ s t : J → 𝔽, Conserved R u site s ∧ Conserved R u site t ∧
    ∀ j, s j = 1 ∨ t j = 1

def PairRows (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool)
    (x : Fin 3 → I × Bool → 𝔽) : Prop :=
  (∀ k, balanced R (x k)) ∧
  (∀ i, (univ.filter fun k => change R (x k) (i,false) = 1).card = 2) ∧
  ∀ j, (univ.filter fun k => x k (u j) + x k (v j) = 1).card = 2

omit [DecidableEq I] in
theorem PairRows.descend (h : Doubled R u v site) {x : Fin 3 → I × Bool → 𝔽}
    (hx : PairRows R u v x) : PlaneFlow R u site := by
  let s (k : Fin 3) (j) := x k (u j) + x k (v j)
  have hs (k) : Conserved R u site (s k) := h.descend (hx.1 k) (fun _ => rfl)
  refine ⟨s 0,s 1,hs _,hs _,fun j => ?_⟩
  have he : (univ.filter fun k => s k j = 1).card = 2 := hx.2.2 j
  rw [card_filter,Fin.sum_univ_three] at he
  by_cases h₀ : s 0 j = 1
  · exact .inl h₀
  by_cases h₁ : s 1 j = 1
  · exact .inr h₁
  rw [if_neg h₀,if_neg h₁] at he
  split at he <;> omega

variable [Fintype B] [DecidableEq B]

private def readVisit (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) (i : I) :
    Dual 𝔽 ↥(stable R u v) where
  toFun x := change R x.val (i,false)
  map_add' _ _ := change_add _ _ _
  map_smul' _ _ := change_smul _ _ _

/-- Preserve the two specified flows. Obtain a change at each vertex in one or both sets. -/
theorem Doubled.lift_both (h : Doubled R u v site) (hl : LocalCircuit R u v site)
    {s t : J → 𝔽} (hs : Conserved R u site s) (ht : Conserved R u site t) :
    ∃ x y : I × Bool → 𝔽, balanced R x ∧ balanced R y ∧ Sums u v x s ∧ Sums u v y t ∧
      ∀ i, change R x (i,false) = 1 ∨ change R y (i,false) = 1 := by
  obtain ⟨x,hx,hxs⟩ := h.lift hs
  obtain ⟨y,hy,hyt⟩ := h.lift ht
  let c (z : I × Bool → 𝔽) (i : I) := change R z (i,false)
  obtain ⟨a,b,he⟩ := local_changes (readVisit R u v) site (h.local_free hl) h.sparse (c x) (c y)
  have keep (z : I × Bool → 𝔽) (hz : balanced R z) (w : ↥(stable R u v)) :
      balanced R (w.val + z) := by
    intro i
    rw [change_add,change_add,(mem_stable.mp w.property).2 i,hz i]
  have keep' {z : I × Bool → 𝔽} {r : J → 𝔽} (hz : Sums u v z r)
      (w : ↥(stable R u v)) : Sums u v (w.val + z) r := by
    intro j
    rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,equal_at w j,bit_cancel,zero_add,hz j]
  refine ⟨a.val+x,b.val+y,keep _ hx _,keep _ hy _,keep' hxs _,keep' hyt _,fun i => ?_⟩
  rw [change_add,change_add]
  exact he i

theorem three_bits (a b c : 𝔽) (hc : c = a + b) (hn : a = 1 ∨ b = 1) :
    (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) = 2 := by
  revert a b c
  decide

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem three_of_sets {x y : I × Bool → 𝔽} (hx : balanced R x) (hy : balanced R y)
    (he : ∀ i, change R x (i,false) = 1 ∨ change R y (i,false) = 1)
    (hn : ∀ j, x (u j) + x (v j) = 1 ∨ y (u j) + y (v j) = 1) :
    ∃ z, PairRows R u v z := by
  refine ⟨![x,y,x+y],?_,fun i => ?_,fun j => ?_⟩
  · have hz : balanced R (x+y) := by
      rw [balanced_iff,map_add,balanced_iff.mp hx,balanced_iff.mp hy,add_zero]
    intro k
    refine Fin.cases hx ?_ k
    exact Fin.cases hy (fun a => by rw [Fin.fin_one_eq_zero a]; exact hz)
  · rw [card_filter,Fin.sum_univ_three]
    exact three_bits _ _ _ (change_add x y _) (he i)
  rw [card_filter,Fin.sum_univ_three]
  change (if x (u j) + x (v j) = 1 then 1 else 0) +
    (if y (u j) + y (v j) = 1 then 1 else 0) +
    (if x (u j) + y (u j) + (x (v j) + y (v j)) = 1 then 1 else 0) = 2
  rw [add_add_add_comm (x (u j))]
  exact three_bits _ _ _ rfl (hn j)

/-- The criterion concerns the simultaneous change and pair counts. -/
theorem Doubled.three_iff (h : Doubled R u v site) (hl : LocalCircuit R u v site) :
    (∃ x, PairRows R u v x) ↔ PlaneFlow R u site := by
  constructor
  · rintro ⟨x,hx⟩
    exact hx.descend h
  rintro ⟨s,t,hs,ht,hn⟩
  obtain ⟨x,y,hx,hy,hxs,hyt,he⟩ := h.lift_both hl hs ht
  exact three_of_sets hx hy he (fun j => by rw [hxs j,hyt j]; exact hn j)

#print axioms PairRows.descend
#print axioms Doubled.lift_both
#print axioms Doubled.three_iff

end
end RailBridge.Pairs
