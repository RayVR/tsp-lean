import SquareOrders
import SquareWalk
import SquareUsage

/-!
# Eight tours for one matching

Select the protected ends, the signs on the unmatched squares and the legs for repair.
Each of the three choices has two values. The sum of the eight costs has a bound for each metric.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [DecidableEq I] in
private theorem sum_eight (w : Bool → Bool → Bool → I → ℝ) :
    (∑ d, ∑ s, ∑ k, ∑ p, w d s k p) = ∑ p, ∑ d, ∑ s, ∑ k, w d s k p := by
  simp only [Fintype.sum_bool, sum_add_distrib]

theorem square_eight [Nontrivial V]
    (r : V) (L : I × Bool → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hall : Connected (fun j : (I × Bool) × Bool => (j.1, (squareCaps R t j).1)) univ) :
    ∃ l : Bool → Bool → Bool → List V,
      (∀ d s k, IsTour r (l d s k)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      let w := fun j => c (portCity r L j) (portCity r L (squareCaps R t j))
      let a := fun p => w (sidePort R t p false)
      let b := fun p => w (sidePort R t p true)
      (∑ d, ∑ s, ∑ k, pathCost c r (l d s k) r) ≤
      ∑ p : I × Bool, if p.1 ∈ D then 16 * line c (L p) + 4 * a p + 8 * b p
        else 8 * line c (L p) + 6 * a p + 4 * b p := by
  obtain ⟨u, z, hu, hz, hleg⟩ := square_orders R t D hR htri hD
  have hw (d s k : Bool) :=
    square_walk r L hcover hL R t D (fun p => u p ^^ d) (crossBit D (z d) s) k
      htri hD (fun p => by cases d <;> simp [hu p]) (hleg d s)
      (crossBit_spec D (z d) s (hz d)) hall
  choose l hl he using hw
  refine ⟨l, hl, ?_⟩
  intro c hc h0 ht w a b
  let cost := fun d s k (p : I × Bool) =>
    let q := crossBit D (z d) s
    let y := innerBit R t D q
    let h := repairBit R D (fun i => u i ^^ d) y k
    (if y p then a p else 0) + (if q p then b p else 0) + 2 * (if h p then a p else 0)
  let rail := fun p : I × Bool => line c (L p) + if p.1 ∈ D then line c (L p) else 0
  calc
    _ ≤ ∑ d, ∑ s, ∑ k, ∑ p, (rail p + cost d s k p) := by
      refine sum_le_sum fun d _ => sum_le_sum fun s _ => sum_le_sum fun k _ => ?_
      rw [sum_add_distrib]
      exact he d s k c hc h0 ht
    _ = _ := by
      rw [sum_eight]
      apply sum_congr rfl
      intro p _
      have h : (∑ d, ∑ s, ∑ k, cost d s k p) =
          if p.1 ∈ D then 4 * a p + 8 * b p else 6 * a p + 4 * b p :=
        square_usage R t D htri hD u z p (a p) (b p)
      simp only [sum_add_distrib, h, sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, rail]
      split <;> ring

#print axioms square_eight

end RailBridge
