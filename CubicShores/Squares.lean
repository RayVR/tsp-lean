import CubicShores.Walks
import CubicShores.Weighted
import HexagonFeasible

/-!
# Four thirds on unequal squares with a bipartite cubic quotient

The proof permits different weights on different squares.
In the main interval the input satisfies all subtour constraints.
A spare edge permits a lower light weight for the price bound.
-/

namespace CubicShores
open Finset Hexagon FractionalCuts FundamentalMatch TSPRealTours RailBridge

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    [DecidableEq E] {w : Wiring V E} {z : V → Bool}
    (hz : Bipartite w z) (hn : Noncrossing w)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)

include hz hn hc

theorem with_spares (D : Finset E) (hd : D.card ≤ 3)
    (a : E → ℝ) (ha : ∀ e, (if e ∈ D then 1/4 else 1/3) ≤ a e) (hu : ∀ e, a e ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    let d := fun t => c (w.link t).1 (w.link t).2
    ∃ l, IsTour u l ∧ pathCost c u l u ≤
      4/3 * objective c (squareTable w.square step heavy w.light a) -
        (∑ e, min (w.heavyPrice d e) (lightPrice d e)) / 6 := by
  obtain ⟨p,hp,h⟩ := nine_walks hz hn hc
  obtain ⟨m,hm,hs,hb⟩ := h (fun _ => D) (fun _ => hd)
  refine weighted_tour hc (fun j : Fin 3 × Fin 3 => m j.1 j.2) (fun j => hm j.1 j.2)
    ?_ ?_ a ?_ hu u c cs cz ct
  · intro j v
    simpa only [ne_eq,hs,not_not] using hp j.1 v
  · intro e
    rw [card_filter,Fintype.sum_prod_type]
    simp [hs,eq_comm]
  intro e
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod,Fintype.card_fin,← Nat.cast_sum]
  have hl := Nat.cast_le (α := ℝ) |>.mpr (hb e)
  have h₀ := ha e
  split at h₀ <;> rename_i he <;> simp [he] at hl <;> push_cast <;> linarith

theorem unequal_squares (a : E → ℝ) (ha : ∀ e, 1/3 ≤ a e) (hu : ∀ e, a e ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    let x := squareTable w.square step heavy w.light a
    let d := fun t => c (w.link t).1 (w.link t).2
    SubtourFeasible x ∧ ∃ l, IsTour u l ∧
      pathCost c u l u ≤ 4/3 * objective c x -
        (∑ e, min (w.heavyPrice d e) (lightPrice d e)) / 6 := by
  exact ⟨w.variable_feasible hc a ha hu,with_spares hz hn hc ∅ (by simp) a
    (by simpa using ha) hu u c cs cz ct⟩

#print axioms with_spares
#print axioms unequal_squares

end CubicShores
