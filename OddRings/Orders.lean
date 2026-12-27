import SixBlocks.PortCuts

/-!
# A six-regular expander in three cyclic orders

Use two orders for expansion and a third for the minimum cut.
Replace each vertex by a chain with three parallel links at each step.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Branch Paired PairRank SixBlock Layers Equiv

variable {I : Type} {p : Fin 3 → Perm I}

def sockets (p : Fin 3 → Perm I) : I × Hub ≃ (I × Fin 3) × Bool where
  toFun
    | (i,false,j) => ((i,j),false)
    | (i,true,j) => (((p j).symm i,j),true)
  invFun
    | ((i,j),false) => (i,false,j)
    | ((i,j),true) => (p j i,true,j)
  left_inv := by rintro ⟨i,_|_,j⟩ <;> simp
  right_inv := by rintro ⟨⟨i,j⟩,_|_⟩ <;> simp

variable [Fintype I]

theorem changes_sum (p : Fin 3 → Perm I) (f : I → Bool) :
    boundary (baseSix (sockets p)) f = ∑ j, ∑ i, jump (f i) (f (p j i)) := by
  rw [boundary,Fintype.sum_prod_type,sum_comm]
  rfl

theorem orders_six (hp : ∀ j, CyclicOrder (p j)) (f) (hf : PathSubtour.Nonconstant f) :
    6 ≤ boundary (baseSix (sockets p)) f := by
  rw [changes_sum]
  have h := sum_le_sum (s := univ) fun j _ => two_changes (hp j) hf
  simpa using h

theorem orders_exist {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : Fin 3 → Perm (Fin m), (∀ j, CyclicOrder (p j)) ∧ Expands (baseSix (sockets p)) 32 := by
  obtain ⟨σ,τ,hσ,hτ,he⟩ := expanding_cycles hm
  let p : Fin 3 → Perm (Fin m) := ![σ,τ,σ]
  refine ⟨p,?_,fun f => ?_⟩
  · intro j
    fin_cases j
    · exact hσ
    · exact hτ
    exact hσ
  obtain ⟨b,hb⟩ := he f
  refine ⟨b,hb.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [changes_sum,Fin.sum_univ_three]
  exact Nat.le_add_right _ _

def spanEdge (u : Fin 7 × Fin 3) := (u.1.castSucc, u.1.succ)

def tip (w : Hub) : Fin 8 := if w.1 then 7 else 0

private def bits (a b c d e f g h : Bool) : Fin 8 → Bool := ![a,b,c,d,e,f,g,h]

private theorem local_test (a b c d e f g h : Bool) :
    let y := bits a b c d e f g h
    (PathSubtour.Nonconstant y → 3 ≤ boundary spanEdge y) ∧
      ∀ z : Bool, 0 < minority y z → 6 ≤ boundary spanEdge y + minority (y ∘ tip) z := by
  revert a b c d e f g h
  unfold PathSubtour.Nonconstant
  decide +kernel

theorem span_bounds (y : Fin 8 → Bool) :
    (PathSubtour.Nonconstant y → 3 ≤ boundary spanEdge y) ∧
      ∀ z : Bool, 0 < minority y z → 6 ≤ boundary spanEdge y + minority (y ∘ tip) z := by
  have h : y = bits (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact local_test _ _ _ _ _ _ _ _

theorem span_six [Nontrivial I] (hp : ∀ j, CyclicOrder (p j))
    (f : I × Fin 8 → Bool) (hf : PathSubtour.Nonconstant f) :
    6 ≤ boundary (assembly (sockets p) spanEdge tip) f := by
  apply le_of_not_gt
  intro h
  obtain ⟨b,hb⟩ := below_six (orders_six hp) (fun y => (span_bounds y).1) f h
  have he (i : I) : minority (piece f i) b = 0 :=
    Nat.eq_zero_of_not_pos fun h' => (not_le.mpr h) (((span_bounds _).2 b h').trans (hb i).1)
  obtain ⟨⟨i,u⟩,⟨j,v⟩,hne⟩ := hf
  exact hne ((all_bits (he i) u).trans (all_bits (he j) v).symm)

theorem span_expands (he : Expands (baseSix (sockets p)) 32) :
    Expands (assembly (sockets p) spanEdge tip) 259 := by
  have h := assemble_expands he (fun y => (span_bounds y).1) tip (h := 3) (by decide)
  exact h

#print axioms orders_exist
#print axioms span_six
#print axioms span_expands

end
end RailBridge.OddRing
