import SquareJoinLaw
import ReserveCycle

/-!
# A connected even subgraph with a small set of exceptions

The subgraph can have vertices of degree four or more.
Only small cuts have a requirement on its edges.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

theorem square_cycle_reserve (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (S X : Finset I)
    (hS : RailBridge.Connected (squareEnds v pi) S)
    (hsEven : ∀ g : F → Bool,
      Even (S.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (htwo : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card < k + 2 →
      ((S \ X).filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 2)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 4 / (k:ℝ)^2) (hx : t * X.card ≤ 1 - t)
    (a : I → ℝ)
    (ha : ∀ i, (5 - 2 / (Fintype.card F : ℝ) - t) / (4 * k) ≤ a i)
    (ha' : ∀ i, 4 * a i ≤ (4 - 2 / (Fintype.card F : ℝ)) / k + 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  classical
  letI : Nonempty F := ⟨pi r⟩
  have ht1 : 0 < 1 - t := (RailBridge.cycle_param_bounds k hk t ht').1
  obtain ⟨R,_,w,T,hw0,hw1,hT,hmean⟩ := RailBridge.connection_distribution _ _
    (RailBridge.cycle_residual (squareEnds v pi) k hk hcut S X htwo t ht ht' hx)
  let z : Option R → ℝ
    | none => t
    | some i => (1-t) * w i
  let U : Option R → Finset I
    | none => S
    | some i => T i
  refine square_even_mass hs hM hH hL hMi hHi he hc hcomm hv hw k hk hcut hsize z
    ?_ ?_ U ?_ ?_ {none} ?_ t ?_ a ha ha' hn r c cs cz ct
  · rintro (_|s)
    · exact ht
    · exact mul_nonneg ht1.le (hw0 s)
  · rw [Fintype.sum_option]
    simp [z,← mul_sum,hw1]
  · rintro (_|s)
    · exact hS
    · exact hT s
  · intro i
    have hh := mul_le_mul_of_nonneg_left (hmean i) ht1.le
    rw [mul_div_cancel₀ _ ht1.ne'] at hh
    rw [Fintype.sum_option]
    simp only [z,U,mul_assoc,← mul_sum]
    by_cases h : i ∈ S <;> simp [h] at hh ⊢ <;> linarith
  · intro s hs
    rw [mem_singleton.mp hs]
    exact hsEven
  · rw [sum_singleton]

#print axioms square_cycle_reserve

end FundamentalMatch
