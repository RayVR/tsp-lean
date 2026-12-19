import SquareOrders
import PairWalk
import PairUsage

/-!
# Eight tours for one matching

Select the protected ends, the signs on the unmatched chains and the legs for repair.
Each choice has two values. The sum of the eight costs has a bound for each metric.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {V B X : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X]

private theorem sum_eight {I : Type} [Fintype I] (w : Bool → Bool → Bool → I → ℝ) :
    (∑ d, ∑ s, ∑ k, ∑ p, w d s k p) = ∑ p, ∑ d, ∑ s, ∑ k, w d s k p := by
  simp only [Fintype.sum_bool, sum_add_distrib]

theorem square_eight [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ p, x ∈ L p)
    (hL : ∀ p, 2 ≤ (L p).length)
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    ∃ l : Bool → Bool → Bool → List X,
      (∀ d s k, IsTour r (l d s k)) ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      let w := fun u => c (portCity r L u) (portCity r L (squareCaps a t u))
      let A := fun p => w (sidePort a t p false)
      let b := fun p => w (sidePort a t p true)
      (∑ d, ∑ s, ∑ k, pathCost c r (l d s k) r) ≤
      ∑ p, squareFee (decide (a (a p) = p)) (decide ((j p).1 ∈ D)) (line c (L p)) (A p) (b p) := by
  letI : Nonempty B := ⟨(j (hcover r).choose).1⟩
  obtain ⟨u, z, hu, hz, hleg⟩ := square_orders R (t ∘ i) D hR htri hD
  have hw (d s k : Bool) :=
    let q := crossBit D (z d) s
    let y := innerBit R (t ∘ i) D q
    let g := fun p => u p ^^ d
    have hq := crossBit_spec D (z d) s (hz d)
    square_walk r L hcover hL a t (pairMark j D) (pairDouble a j t D (q ∘ j))
      (pairRow a j t D (q ∘ j)) (q ∘ j) (pairRepair a j (repairBit R D g y k))
      (by simp [pairRow, pairMark_eq j D hj])
      (pairDouble_count a R j i t D (q ∘ j) hj hd hi hji hij ha hD) (pair_cross j D q hj hq)
      (chain_links a R j i t D q g k hj hd hi hji hij ha htri hD
        (fun p => by cases d <;> simp [g,hu p]) (hleg d s) hq hall)
  choose l hl he using hw
  refine ⟨l, hl, ?_⟩
  intro c hc h0 ht w A b
  have hn (x y : X) : 0 ≤ c x y := by linarith only [h0 x, hc x y, ht x y x]
  let cost := fun d s k p =>
    let q := crossBit D (z d) s
    let y := innerBit R (t ∘ i) D q
    let h := repairBit R D (fun v => u v ^^ d) y k
    chainFee a j t D q h p (line c (L p)) (A p) (b p)
  calc
    _ ≤ ∑ d, ∑ s, ∑ k, ∑ p, cost d s k p := by
      refine sum_le_sum fun d _ => sum_le_sum fun s _ => sum_le_sum fun k _ => ?_
      simp only [cost, chainFee]
      rw [sum_add_distrib]
      exact he d s k c hc h0 ht
    _ ≤ _ := by
      rw [sum_eight]
      exact sum_le_sum fun p _ =>
        chain_usage a R j i t D hd hi hji hij ha htri hD u z p _ _ _ (hn _ _)

#print axioms square_eight

end RailBridge
