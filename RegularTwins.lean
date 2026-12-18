import BalancedRegular

/-!
# Two colors from a balanced orientation

Use one vertex for the tails and one for the heads in each city.
Connect this pair by h parallel edges. The total degree is 2h on each side.
-/

namespace RailBridge.Join

open Finset EvenComplements

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]
    {g d : E → V × V} {h : ℕ}

def twinEdges (d : E → V × V) (h : ℕ) : E ⊕ (V × Fin h) → (V × Bool) × (V × Bool)
  | .inl e => (((d e).1, false), ((d e).2, true))
  | .inr ⟨v,_⟩ => ((v, false), (v, true))

theorem twins_degree (hd : ∀ q : V → ℕ, (∑ e, q (d e).1) = h * ∑ v, q v ∧
      (∑ e, q (d e).2) = h * ∑ v, q v)
    (q : V × Bool → ℕ) :
    (∑ e, (q (twinEdges d h e).1 + q (twinEdges d h e).2)) =
      (h + h) * ∑ v, q v := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    twinEdges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    ← mul_sum, (hd (fun v => q (v,false))).1, (hd (fun v => q (v,true))).2]
  ring

theorem twins_cut (hs : ∀ e, SameEnds (d e) (g e))
    (hi : ∀ q : V → ℕ, (∑ e, q (d e).2) = h * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → h + h ≤ boundary g f)
    (f : V × Bool → Bool) (hf : PathSubtour.Nonconstant f) :
    h + h ≤ boundary (twinEdges d h) f := by
  let L := fun v => f (v,false)
  let R := fun v => f (v,true)
  have form : boundary (twinEdges d h) f =
      (∑ e, jump (L (d e).1) (R (d e).2)) + h * ∑ v, jump (L v) (R v) := by
    simp only [L, R, boundary, Fintype.sum_sum_type, Fintype.sum_prod_type,
      twinEdges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  rw [form, ← hi (fun v => jump (L v) (R v)), ← sum_add_distrib]
  by_cases hL : PathSubtour.Nonconstant L
  · refine (hc L hL).trans (sum_le_sum fun e _ => ?_)
    have tri (a b c : Bool) : jump a b ≤ jump a c + jump b c := by
      cases a <;> cases b <;> cases c <;> decide
    have swap (a b : Bool) : jump a b = jump b a := by simp [jump, eq_comm]
    rcases hs e with he|he
    · rw [he]
      exact tri _ _ _
    · rw [he, swap (L (g e).1) (L (g e).2)]
      exact tri _ _ _
  have hform (u v : V) : L u = L v := by
    by_contra hn
    exact hL ⟨u,v,hn⟩
  obtain ⟨p, hp⟩ : ∃ p, L p ≠ R p := by
    by_contra! he
    have eq (x : V × Bool) : f x = L x.1 := by
      rcases x with ⟨x,_|_⟩
      · rfl
      · exact (he x).symm
    obtain ⟨u,v,huv⟩ := hf
    exact huv ((eq u).trans ((hform u.1 v.1).trans (eq v).symm))
  have hpos : 1 ≤ ∑ v, jump (L v) (R v) := by
    have h1 : jump (L p) (R p) = 1 := by simp [jump, hp]
    exact h1.ge.trans (single_le_sum (f := fun v => jump (L v) (R v))
      (fun _ _ => Nat.zero_le _) (mem_univ p))
  have hle : h ≤ ∑ e, jump (L (d e).2) (R (d e).2) := by
    rw [hi (fun v => jump (L v) (R v))]
    exact Nat.le_mul_of_pos_right h hpos
  rw [sum_add_distrib]
  refine Nat.add_le_add (hle.trans_eq ?_) hle
  exact sum_congr rfl fun e _ => by rw [hform (d e).2 (d e).1]

theorem twins_cost (h : ℕ) (hs : ∀ e, SameEnds (d e) (g e)) (c : V → V → ℝ)
    (hc : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) :
    (∑ e, c (twinEdges d h e).1.1 (twinEdges d h e).2.1) =
      ∑ e, c (g e).1 (g e).2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, twinEdges, hd,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun e _ => by
    rcases hs e with he|he <;> rw [he]
    · exact hc _ _

#print axioms twins_degree
#print axioms twins_cut
#print axioms twins_cost

end
end RailBridge.Join
