import GirthTours.Widths
import LayerExpansion
import CyclicFactor

/-!
# All unions of factor cycles have large cuts

The smaller side has at least L vertices. Expansion and
the bound for a minimum shore give the required width.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

omit [DecidableEq E] in
theorem short_side_of_bound {p t : ℕ} (hL : 0 < L)
    (hx : Layers.Expands g K) (hk : K * t ≤ p)
    (hbnd : ∀ A : Finset V, L ≤ A.card → A.card < p → t ≤ (border g A).card)
    (f : V → Bool) (hw : boundary g f < t) :
    ∃ b : Bool, (univ.filter fun v => f v = b).card < L := by
  obtain ⟨b,hb⟩ := hx f
  let U := univ.filter fun v => f v = !b
  have he : U.card = ∑ v, jump (f v) b := by
    unfold U
    rw [card_filter]
    exact sum_congr rfl fun v _ => by cases b <;> cases f v <;> rfl
  have hu : (border g U).card = boundary g f := by
    simp only [border,boundary,card_filter,mem_filter,mem_univ,true_and,U]
    refine sum_congr rfl fun e _ => ?_
    cases b <;> cases f (g e).1 <;> cases f (g e).2 <;> rfl
  refine ⟨!b,?_⟩
  change U.card < L
  by_contra! ha
  have hp : 0 < K := by
    by_contra! hz
    rw [show K = 0 by omega,zero_mul] at hb
    omega
  have hs := (he.le.trans hb).trans_lt ((Nat.mul_lt_mul_of_pos_left hw hp).trans_le hk)
  exact (not_le_of_gt hw) ((hbnd U ha hs).trans_eq hu)

/-- A small cut has a side with fewer than L vertices. -/
theorem short_side
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (hr : 2 * r < L) (hk : K * (2 * L * (d - 1)) ≤ d ^ r + 2 * (∑ j ∈ range r, d ^ j))
    (hx : Layers.Expands g K)
    (f : V → Bool) (hw : boundary g f < 2 * L * (d - 1)) :
    ∃ b : Bool, (univ.filter fun v => f v = b).card < L := by
  exact short_side_of_bound (by omega) hx hk (fun _ => shore_width hl hd hg hL hd' hr) f hw

/-- This is the factor width used in the cyclic connection estimate. -/
theorem factor_width
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (hr : 2 * r < L) (hk : K * (2 * L * (d - 1)) ≤ d ^ r + 2 * (∑ j ∈ range r, d ^ j))
    (hx : Layers.Expands g K) :
    Join.FactorWidth g (2 * L * (d - 1)) := by
  intro X hX f hn hf
  have he : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card = boundary g f := by
    simp [card_filter,boundary,jump]
  rw [he]
  by_contra! hw
  obtain ⟨b,hb⟩ := short_side hl hd hg hL hd' hr hk hx f hw
  let A := univ.filter fun v => f v = b
  obtain ⟨x,y,hxy⟩ := hn
  have ha : A.Nonempty := by
    by_cases hv : f x = b
    · exact ⟨x,by simp [A,hv]⟩
    have hy : f y = b := (Bool.eq_not_of_ne (Ne.symm hxy)).trans
      ((congrArg Bool.not (Bool.eq_not_of_ne hv)).trans (Bool.not_not _))
    exact ⟨y,by simp [A,hy]⟩
  have hs : Closed g X A := fun e he => by simp [A,hf _ he]
  exact (not_le_of_gt hb) (hg.lower hX ha hs)

#print axioms short_side
#print axioms factor_width

end
end RailBridge.GirthTours
