import PetersenShort

/-!
# Four connected walks on the Petersen ports

Four perfect matchings give the rail multiplicities. Two local cap changes reduce
the two cap loads of four to three. Explicit distances certify connectivity.
-/

namespace Petersen.Four

open Finset Petersen.Short

noncomputable section

private def rail : Fin 4 → Edge → ℕ :=
  ![![1,1,2,1,2,1,2,1,1,1,1,1,2,2,1],
    ![2,1,1,2,1,1,1,2,1,1,1,1,1,2,2],
    ![1,2,1,1,2,1,1,1,2,1,2,1,1,1,2],
    ![2,1,2,1,1,1,1,1,1,2,2,2,1,1,1]]

private def cap : Fin 4 → Port → ℕ :=
  ![atPort ![1,0,1,1,1,1,0,1,1,0,0,1,1,1,0,0,1,0,0,1,0,1,1,1,1,1,1,1,0,0],
    atPort ![1,1,0,0,1,1,1,1,0,1,0,0,1,1,1,1,0,0,1,0,1,0,0,1,1,1,1,0,1,1],
    atPort ![0,1,1,1,0,0,1,1,1,1,1,0,0,1,1,1,1,1,0,0,1,1,0,0,0,1,1,1,1,1],
    atPort ![1,1,0,1,1,1,0,0,1,1,0,0,1,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1]]

private def rank : Fin 4 → Port → ℕ :=
  ![atPort ![0,1,3,4,5,6,7,8,9,10,1,2,2,3,6,7,6,5,8,7,4,5,4,5,6,6,4,3,5,4],
    atPort ![0,1,2,3,5,5,4,3,2,1,1,2,2,3,4,5,5,6,4,5,3,4,5,6,6,6,7,8,5,4],
    atPort ![0,1,2,3,4,5,4,3,2,1,2,3,3,4,4,5,5,6,3,4,4,5,6,7,6,6,6,5,5,5],
    atPort ![0,1,2,3,4,5,5,4,2,1,1,2,2,3,5,5,6,6,3,4,3,4,4,5,5,5,5,4,5,5]]

/-- Four connected even port walks cover each rail at most six times and each cap at most
three times. Every walk uses every rail. -/
theorem four_walks :
    ∃ (a : Fin 4 → Edge → ℕ) (b : Fin 4 → Port → ℕ),
      (∀ j i, 0 < a j i) ∧
      (∀ i, (∑ j, a j i) ≤ 6) ∧
      (∀ p, (∑ j, b j p) ≤ 3) ∧
      (∀ j p, Even (a j p.1 + b j p + b j (rotor.symm p))) ∧
      ∀ j (g : Port → Bool),
        (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
        (∀ p, 0 < b j p → g p = g (rotor p)) →
        ∀ p q, g p = g q := by
  refine ⟨rail, cap, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Rotation.rotor_symm_eq]
    decide +kernel
  · intro j
    apply connected _ _ (rank j)
    simp only [Rotation.rotor_symm_eq]
    revert j
    decide +kernel

#print axioms four_walks

open RailBridge RailBridge.Subdivision FractionalCuts

/-- The same four walks apply to all positive path lengths. -/
theorem four_packing {V : Type} [Fintype V] [DecidableEq V]
    {L : Edge → List V} {r : V} {x : V → V → ℝ}
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, RailMixture.line c (L i)) + portSum r L rotor c / 2) :
    WalkPacking x 4 (2 * (↑(3 : ℕ) : ℝ)) := by
  obtain ⟨a,b,ha,hr,hb,he,hc⟩ := four_walks
  refine walk_budget_of_steps hcover (fun i => Nat.le_of_succ_le (hL i)) hx hv a b (fun j e => a j e.1)
    (fun e => hr _) hb he (fun _ _ => rfl) (fun _ _ h => h) ?_ hc
  intro j e f _ hz
  exact ((ha j e.1).ne' hz).elim

#print axioms four_packing

end

end Petersen.Four
