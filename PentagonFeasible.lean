import PentagonOrders
import ChordFourThirds
import BudgetCuts

/-!
# Feasibility and three closed walks for a pair of pentagons

The internal walks with odd degrees at the two endpoints give three closed walks.
Their total use of the fifth rail is three.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

/-- Edge weight of the five-cycle on `Fin 5`. -/
private def pentagonEdge (a b : Fin 5) : ℝ :=
  if a + 1 = b ∨ b + 1 = a then 1 / 2 else 0

private theorem pentagonEdge_diag (a : Fin 5) : pentagonEdge a a = 0 := by
  have h : ∀ k : Fin 5, ¬ (k + 1 = k ∨ k + 1 = k) := by decide
  simp [pentagonEdge, h a]

private theorem pentagonEdge_row_sum (a : Fin 5) :
    ∑ b : Fin 5, pentagonEdge a b = 1 := by
  have hnat : ∀ k : Fin 5,
      (∑ b : Fin 5, if k + 1 = b ∨ b + 1 = k then (1 : ℕ) else 0) = 2 := by
    decide
  have hcast : (∑ b : Fin 5, if a + 1 = b ∨ b + 1 = a then (1 : ℝ) else 0) = 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hnat a)
    simpa [Nat.cast_sum] using h
  calc
    ∑ b : Fin 5, pentagonEdge a b
        = ∑ b : Fin 5, (1 / 2 : ℝ) * (if a + 1 = b ∨ b + 1 = a then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun b _ => ?_
          unfold pentagonEdge
          split_ifs <;> norm_num
    _ = (1 / 2 : ℝ) * ∑ b : Fin 5, (if a + 1 = b ∨ b + 1 = a then (1 : ℝ) else 0) := by
          rw [← mul_sum]
    _ = 1 := by rw [hcast]; norm_num

private theorem pentagonPair_symm (p : Fin 5 → Fin 5) (u v : Bool × Fin 5) :
    pentagonPair p u v = pentagonPair p v u := by
  rcases u with ⟨bu, au⟩
  rcases v with ⟨bv, av⟩
  cases bu <;> cases bv <;> simp [pentagonPair, or_comm, eq_comm]

private theorem pentagonPair_diag_zero (p : Fin 5 → Fin 5) (v : Bool × Fin 5) :
    pentagonPair p v v = 0 := by
  rcases v with ⟨b, a⟩
  cases b
  · exact pentagonEdge_diag a
  · exact pentagonEdge_diag (p a)

private theorem pentagonPair_row {p : Fin 5 → Fin 5} (hp : Function.Injective p)
    (v : Bool × Fin 5) : (∑ w, pentagonPair p v w) = 2 := by
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rcases v with ⟨b, a⟩
  cases b
  · have h1 : ∑ c : Fin 5, pentagonPair p (false, a) (false, c) = 1 := by
      simpa [pentagonPair, pentagonEdge] using pentagonEdge_row_sum a
    have h2 : ∑ c : Fin 5, pentagonPair p (false, a) (true, c) = 1 := by
      simp [pentagonPair]
    linarith
  · have h1 : ∑ c : Fin 5, pentagonPair p (true, a) (true, c) = 1 := by
      calc
        ∑ c : Fin 5, pentagonPair p (true, a) (true, c)
            = ∑ c : Fin 5, pentagonEdge (e a) (e c) := by
              refine sum_congr rfl fun c _ => ?_
              simp [pentagonPair, pentagonEdge, e]
        _ = ∑ c : Fin 5, pentagonEdge (e a) c := Equiv.sum_comp e (fun c => pentagonEdge (e a) c)
        _ = 1 := pentagonEdge_row_sum (e a)
    have h2 : ∑ c : Fin 5, pentagonPair p (true, a) (false, c) = 1 := by
      simp [pentagonPair]
    linarith

theorem pentagon_pair_walks {p : Fin 5 → Fin 5} (hp : Function.Injective p) (h0 : p 0 = 0) :
    SubtourFeasible (pentagonPair p) ∧ WalkPacking (pentagonPair p) 3 4 := by
  refine (Pentagon.three_states hp h0).closed (pentagonPair_symm p) (pentagonPair_diag_zero p)
    (pentagonPair_row hp) ?_ (pentagon_pair_root p)
  intro u v
  simp only [pentagonPair]
  split_ifs
  all_goals
    solve
    | refine ⟨0, ?_⟩; norm_num
    | refine ⟨1, ?_⟩; norm_num
    | refine ⟨2, ?_⟩; norm_num

/-- Replace a unit edge by two pentagons with four unit edges between them.
The second pentagon can have an arbitrary cyclic order. Number each cycle from its attachment vertex. -/
theorem Expansion.pentagons {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {x : V → V → ℝ} {y : W → W → ℝ} (prev : Expansion x y) {u v : W}
    (he : y u v = 1) {p : Fin 5 → Fin 5} (hp : Function.Injective p) (h0 : p 0 = 0) :
    Expansion x (insertPair u v (false,0) (true,0) y
      (fun i j => if (i = (false,0) ∧ j = (true,0)) ∨ (i = (true,0) ∧ j = (false,0))
        then 0 else pentagonPair p i j)) :=
  prev.pair he (pentagon_pair_walks hp h0).1 (pentagon_pair_root p) (Pentagon.three_states hp h0)

#print axioms Expansion.pentagons
#print axioms pentagon_pair_walks

end
end ChordLift
