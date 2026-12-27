import BalancedTurns.Core
import BalancedTurns.CloseCuts

/-!
# The cut bound for the joined graph

If both restrictions change, each interior contributes at least two.
If only one changes, the four links pay at least as much as its two
temporary edges. If neither changes, all four links cross the cut.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem constant_side {f : V → Bool}
    (r : S) (h : ¬ PathSubtour.Nonconstant (fun v : S => f v.val)) {w : V} (hw : w ∈ S) :
    f w = f r.val := by
  by_contra he
  exact h ⟨⟨w,hw⟩,r,he⟩

theorem BalancedJoin.cuts {r : S} {s : ↥Sᶜ} (h : BalancedJoin g S r s a b c d z)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary g f := by
  rw [h.left.boundary_eq r s]
  have hl (i) (hi : i ∈ border g S) := pin_mem hi
  have hr (i) (hi : i ∈ border g Sᶜ) := pin_mem hi
  by_cases hu : PathSubtour.Nonconstant (fun v : S => f v.val)
  · have h₁ := h.left.lower r h.firstLeft.cuts f hu
    by_cases hv : PathSubtour.Nonconstant (fun v : ↥Sᶜ => f v.val)
    · have h₂ := h.right.lower s h.firstRight.cuts f hv
      have hu (i j : Bool) : jump i j ≤ 1 := by unfold jump; split <;> decide
      have := hu (f (pin g S a)) (f (pin g S c))
      have := hu (f (pin g S b)) (f (pin g S d))
      have := hu (f (pin g Sᶜ a)) (f (pin g Sᶜ c))
      have := hu (f (pin g Sᶜ b)) (f (pin g Sᶜ d))
      omega
    rw [constant_side s hv (hr a (by simp [h.right.cut])),
      constant_side s hv (hr b (by simp [h.right.cut])),
      constant_side s hv (hr c (by simp [h.right.cut])),
      constant_side s hv (hr d (by simp [h.right.cut]))]
    have ht : ∀ i j t : Bool, jump i j ≤ jump i t + jump j t := by decide
    have := ht (f (pin g S a)) (f (pin g S c)) (f s.val)
    have := ht (f (pin g S b)) (f (pin g S d)) (f s.val)
    omega
  rw [constant_side r hu (hl a (by simp [h.left.cut])),
    constant_side r hu (hl b (by simp [h.left.cut])),
    constant_side r hu (hl c (by simp [h.left.cut])),
    constant_side r hu (hl d (by simp [h.left.cut]))]
  by_cases hv : PathSubtour.Nonconstant (fun v : ↥Sᶜ => f v.val)
  · have h₂ := h.right.lower s h.firstRight.cuts f hv
    have ht : ∀ i j t : Bool, jump i j ≤ jump t i + jump t j := by decide
    have := ht (f (pin g Sᶜ a)) (f (pin g Sᶜ c)) (f r.val)
    have := ht (f (pin g Sᶜ b)) (f (pin g Sᶜ d)) (f r.val)
    omega
  have hn : f r.val ≠ f s.val := by
    intro he
    have ht (w) : f w = f s.val := by
      by_cases hw : w ∈ S
      · exact (constant_side r hu hw).trans he
      exact constant_side s hv (mem_compl.mpr hw)
    obtain ⟨u,v,hv⟩ := hf
    exact hv ((ht u).trans (ht v).symm)
  rw [constant_side s hv (hr a (by simp [h.right.cut])),
    constant_side s hv (hr b (by simp [h.right.cut])),
    constant_side s hv (hr c (by simp [h.right.cut])),
    constant_side s hv (hr d (by simp [h.right.cut]))]
  simp only [jump,if_neg hn]
  omega

#print axioms BalancedJoin.cuts


end
end RailBridge.FactorSwap
