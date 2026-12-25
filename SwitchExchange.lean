import CellExchange
import SwitchDistance

/-!
# Joint connection costs in the comparison test

A change can depend on its initial row. The two directions of the
four-set inequality give two upper bounds for each repair increase.
Take the smaller bound before the mean. Each bound retains two savings.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype W] [DecidableEq W] [Nonempty W] {g : E → V × V} {G : E → W × W}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {δ l : ℝ} {e f : E}

/-- Each of the four choices of color can depend on the initial row. -/
theorem TestFloor.switch_exchange
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (hp : p ∈ stdSimplex ℝ I) (hx : ∀ i, Parity g (x i))
    (hm : RootMass s p (fun i => cutState (x i ∘ r))) (P : PairCharges g u C)
    (Y : I → E → Bool) (hY : ∀ i, Parity g (Y i))
    (hr : ∀ i j, Y i (r j) = false) (hef : ∀ i, Y i e ≠ Y i f)
    (a b a' b' : I → Bool) :
    let R (y : E → Bool) := ∑ c, fee G w (color y c)
    let D (v t : E → Bool) (i j : Bool) :=
      (fee G w (color v i) - ∑ c, fee G w (color v i ∪ color t c)) +
        (fee G w ∅ + fee G w (color v j) - ∑ c, fee G w (color v j ∩ color t c))
    let z (i : I) := if x i e = x i f then (fun d => x i d ^^ Y i d) else x i
    let S (i : I) := max (D (x i) (Y i) (a i) (b i))
      (2 * (R (x i) - R (Y i)) + D (Y i) (x i) (a' i) (b' i))
    δ + (∑ e, w e) ≤ ∑ i, p i * (P.retained (Y i) (x i) + P.changed (Y i) (z i) +
      6 * R (x i) + (4 - 2 * diff (x i e) (x i f)) * (fee G w ∅ - R (Y i) - S i)) := by
  intro R D z S
  refine (h.switch_distance hall ha hp hx hm P Y hY hr hef).trans ?_
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ ?_)) (hp.1 i)
  · have h₁ := repair_exchange hall (x i) (Y i) (a i) (b i) h.nonneg
    have h₂ := repair_exchange hall (Y i) (x i) (a' i) (b' i) h.nonneg
    rw [show (fun d => Y i d ^^ x i d) = (fun d => x i d ^^ Y i d) by
      funext d; exact Bool.xor_comm _ _] at h₂
    dsimp only [S,D,R]
    rw [le_sub_comm]
    exact max_le (by linarith only [h₁]) (by linarith only [h₂])
  · unfold diff
    split <;> norm_num

#print axioms TestFloor.switch_exchange

end
end RailBridge.Paired
