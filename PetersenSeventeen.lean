import PetersenShort
import RailMultiplicity

/-!
# Thirty short Petersen walks

Each walk uses 17 rail copies and 17 cap edges. The family gives total rail
load 34 and total cap load 17. Thus its normalized load is 17/15 on rails
and 17/30 on cap edges.
-/

namespace Petersen.Seventeen

open Finset

noncomputable section

private def rail : Fin 30 → Edge → ℕ :=
  ![![2,1,1,1,2,2,1,2,0,1,1,1,1,1,0],
    ![2,1,2,1,2,2,1,1,1,1,1,0,0,1,1],
    ![2,1,0,1,2,2,1,1,1,1,1,2,0,1,1],
    ![2,2,1,1,1,1,2,1,0,0,2,1,1,1,1],
    ![2,2,1,1,1,1,2,1,0,0,2,1,1,1,1],
    ![2,2,1,0,1,1,2,1,1,1,1,1,2,0,1],
    ![1,2,2,1,2,1,1,2,1,1,1,1,1,0,0],
    ![1,2,2,1,0,1,1,2,1,1,1,1,1,0,2],
    ![1,2,2,1,1,2,1,2,1,0,1,0,1,1,1],
    ![1,1,2,2,1,0,2,1,2,1,1,1,0,1,1],
    ![2,1,2,2,1,1,1,1,2,1,0,1,1,1,0],
    ![0,1,2,2,1,1,1,1,2,1,0,1,1,1,2],
    ![1,1,1,2,2,1,0,0,1,2,1,1,1,2,1],
    ![1,1,1,2,2,1,0,0,1,2,1,1,1,2,1],
    ![1,0,1,2,2,1,1,1,1,2,0,2,1,1,1],
    ![1,1,0,1,1,2,2,1,1,0,2,1,1,2,1],
    ![1,1,0,1,1,2,0,1,1,2,2,1,1,2,1],
    ![1,0,1,2,1,2,1,1,1,1,2,1,1,2,0],
    ![1,1,1,0,1,2,2,0,1,1,1,2,1,1,2],
    ![1,1,1,0,1,0,2,2,1,1,1,2,1,1,2],
    ![1,1,0,1,2,1,2,1,1,1,0,2,1,1,2],
    ![1,1,1,1,0,1,0,2,2,1,2,1,2,1,1],
    ![2,1,1,0,1,1,1,2,1,1,2,0,2,1,1],
    ![0,1,1,2,1,1,1,2,1,1,2,0,2,1,1],
    ![1,2,1,1,0,1,1,1,2,1,1,2,0,2,1],
    ![1,0,1,1,0,1,1,1,2,1,1,2,2,2,1],
    ![0,1,1,1,1,1,1,0,2,2,1,2,1,2,1],
    ![1,2,1,1,1,0,1,1,0,2,1,1,2,1,2],
    ![1,0,1,1,1,0,1,1,2,2,1,1,2,1,2],
    ![0,1,2,1,1,1,1,1,1,2,1,1,2,0,2]]

private def cap : Fin 30 → Port → ℕ :=
  ![Petersen.Short.atPort ![0,1,0,0,1,0,1,1,1,0,0,1,1,1,1,0,1,1,0,0,1,1,0,0,0,1,1,0,1,1],
    Petersen.Short.atPort ![0,1,0,1,1,0,1,1,1,0,0,1,1,0,0,0,0,1,0,1,1,1,1,1,1,1,0,0,0,1],
    Petersen.Short.atPort ![0,1,0,1,1,1,0,1,1,0,0,1,1,0,0,0,1,0,0,1,1,1,1,0,1,1,1,0,0,1],
    Petersen.Short.atPort ![1,0,0,1,0,0,1,0,1,1,0,1,0,1,1,1,1,1,1,1,0,1,1,0,0,0,1,0,1,0],
    Petersen.Short.atPort ![1,0,0,1,0,0,1,0,1,1,0,0,0,1,1,0,1,1,1,1,1,0,1,0,1,0,1,1,1,0],
    Petersen.Short.atPort ![1,0,0,1,0,1,1,1,0,1,0,1,0,1,1,1,0,0,1,1,0,0,1,1,0,1,1,1,0,0],
    Petersen.Short.atPort ![1,1,1,0,0,1,0,1,1,0,0,1,0,1,0,1,1,0,0,0,0,0,0,1,1,1,1,1,1,1],
    Petersen.Short.atPort ![0,1,1,0,0,1,0,1,1,1,1,1,0,1,0,1,1,0,0,1,0,0,0,1,1,0,1,1,0,1],
    Petersen.Short.atPort ![1,1,1,0,0,1,0,0,1,0,1,0,0,0,0,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1],
    Petersen.Short.atPort ![1,0,1,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1,1,1,1,0,0,1,1,1,0,0,1],
    Petersen.Short.atPort ![0,1,0,1,1,0,0,1,0,0,1,0,1,1,0,1,0,1,1,0,1,1,0,0,0,1,1,1,1,1],
    Petersen.Short.atPort ![1,1,0,1,1,0,0,1,0,1,0,0,1,0,0,1,0,1,1,0,1,1,1,0,0,1,1,1,1,0],
    Petersen.Short.atPort ![0,0,1,0,1,1,1,0,0,1,1,1,1,1,1,1,0,1,0,1,0,0,1,0,1,0,0,1,1,0],
    Petersen.Short.atPort ![0,0,1,0,1,1,1,0,0,1,1,0,1,1,1,1,0,0,0,1,1,0,1,1,1,0,1,0,1,0],
    Petersen.Short.atPort ![0,1,1,1,0,1,1,0,0,1,1,0,0,1,1,1,0,1,0,1,1,1,0,1,0,0,0,1,1,0],
    Petersen.Short.atPort ![1,1,0,1,1,1,0,0,1,0,1,0,0,1,0,1,1,0,1,1,0,1,1,1,0,0,1,0,1,0],
    Petersen.Short.atPort ![1,0,1,1,1,1,0,1,0,0,1,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0,1,0,1,0],
    Petersen.Short.atPort ![1,1,1,1,0,1,1,0,1,0,1,0,0,1,1,1,0,0,0,0,0,1,0,1,0,1,1,0,1,1],
    Petersen.Short.atPort ![0,0,1,0,1,1,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,0,1,1,1,0,0,1,0],
    Petersen.Short.atPort ![1,0,1,1,0,1,1,1,0,0,1,1,1,0,0,1,0,1,1,0,1,0,0,1,1,1,0,0,1,0],
    Petersen.Short.atPort ![0,0,1,1,1,1,0,0,0,1,1,0,1,0,0,1,1,1,1,0,1,1,0,1,0,1,0,1,1,0],
    Petersen.Short.atPort ![0,0,1,0,1,0,1,1,1,1,1,0,1,1,1,0,1,0,0,1,1,0,1,1,0,1,0,1,0,0],
    Petersen.Short.atPort ![1,0,1,0,1,1,1,1,0,1,0,0,0,0,1,0,0,1,1,1,1,0,1,1,0,1,0,1,0,1],
    Petersen.Short.atPort ![1,1,0,0,1,0,0,1,0,1,0,0,1,0,1,0,1,1,1,1,1,0,1,1,0,1,0,1,0,1],
    Petersen.Short.atPort ![0,0,0,1,0,0,1,1,1,1,1,1,1,0,1,0,1,0,0,1,0,1,1,0,1,1,0,1,0,1],
    Petersen.Short.atPort ![0,1,1,1,0,0,1,1,1,1,1,1,0,0,1,0,1,0,0,0,0,1,1,0,1,0,0,1,1,1],
    Petersen.Short.atPort ![1,1,0,0,1,0,1,0,1,1,0,1,1,0,1,1,1,0,1,0,0,0,1,0,1,1,0,1,0,1],
    Petersen.Short.atPort ![1,1,1,0,1,0,1,0,1,0,1,1,0,1,0,0,1,1,1,0,1,1,0,0,1,0,1,0,0,1],
    Petersen.Short.atPort ![1,1,1,1,0,1,0,0,1,0,1,1,0,1,1,0,0,1,1,0,1,1,0,0,1,0,1,0,0,1],
    Petersen.Short.atPort ![1,1,0,0,0,1,0,0,1,1,0,1,1,1,1,0,1,0,1,0,0,1,0,1,1,0,1,1,0,1]]

private def rank : Fin 30 → Port → ℕ :=
  ![Petersen.Short.atPort ![0,1,2,3,5,6,8,9,10,11,11,10,2,3,4,5,7,7,11,12,11,12,5,6,13,14,8,9,13,4],
    Petersen.Short.atPort ![0,1,2,3,4,5,12,11,10,11,11,10,2,3,5,6,13,14,9,8,9,8,4,13,7,7,12,11,6,5],
    Petersen.Short.atPort ![0,1,2,3,4,13,12,11,10,11,11,10,2,3,5,6,14,13,9,8,9,8,4,5,7,7,12,11,6,5],
    Petersen.Short.atPort ![0,1,10,9,8,7,5,4,2,1,1,2,9,8,10,11,6,5,3,11,13,12,7,6,13,12,4,3,10,9],
    Petersen.Short.atPort ![0,1,10,9,8,7,5,4,2,1,1,2,10,9,10,11,6,6,3,12,3,4,8,7,12,13,5,4,11,10],
    Petersen.Short.atPort ![0,1,9,8,9,10,11,3,2,1,1,2,10,9,7,6,12,13,4,5,4,5,10,11,7,6,12,3,7,8],
    Petersen.Short.atPort ![0,1,2,3,12,11,12,13,12,13,1,2,3,4,7,6,10,9,11,10,4,5,6,7,7,8,8,3,9,5],
    Petersen.Short.atPort ![0,1,2,3,12,11,12,13,12,1,2,3,3,4,8,7,10,9,11,10,5,6,6,7,8,9,8,4,6,5],
    Petersen.Short.atPort ![0,1,2,3,8,7,6,5,3,2,1,2,3,4,12,11,8,9,4,8,13,12,5,10,10,9,11,12,7,6],
    Petersen.Short.atPort ![0,1,3,4,5,6,5,4,3,2,1,11,2,3,6,7,13,12,5,6,10,9,10,11,8,7,13,12,8,9],
    Petersen.Short.atPort ![0,1,2,3,4,5,14,13,14,13,12,11,2,3,5,6,8,7,12,11,10,7,5,6,8,9,8,9,10,4],
    Petersen.Short.atPort ![0,11,12,13,12,13,4,3,2,1,1,2,10,9,11,10,7,6,4,5,3,9,8,7,8,7,5,4,6,7],
    Petersen.Short.atPort ![0,1,3,4,6,7,8,9,2,1,2,3,2,13,5,7,9,10,11,10,5,6,12,11,8,9,5,4,11,12],
    Petersen.Short.atPort ![0,1,3,4,6,7,8,9,2,1,2,3,2,12,5,6,9,10,10,9,4,5,13,12,7,8,11,12,10,11],
    Petersen.Short.atPort ![0,1,2,13,12,11,10,11,2,1,2,3,3,4,12,11,9,8,8,7,4,10,8,7,9,8,6,5,6,5],
    Petersen.Short.atPort ![0,1,2,3,4,7,6,5,3,2,1,2,14,13,5,6,8,9,4,10,8,7,12,11,8,9,10,11,11,12],
    Petersen.Short.atPort ![0,1,3,4,5,6,5,4,3,2,1,2,2,12,6,7,7,8,12,11,9,8,11,10,9,10,9,10,12,13],
    Petersen.Short.atPort ![0,1,2,12,13,12,11,12,3,2,1,2,3,4,11,10,10,9,4,5,10,9,6,7,8,7,8,9,6,5],
    Petersen.Short.atPort ![0,1,3,4,6,7,8,3,2,1,13,12,2,3,5,9,9,10,4,5,11,10,12,11,8,7,12,13,6,7],
    Petersen.Short.atPort ![0,1,3,4,5,6,7,4,3,2,1,13,2,3,11,10,8,9,5,6,12,11,11,10,9,8,11,12,7,8],
    Petersen.Short.atPort ![0,1,3,4,5,10,11,12,2,1,2,3,2,3,6,7,9,8,13,12,4,8,8,7,9,10,6,5,11,12],
    Petersen.Short.atPort ![0,1,3,4,6,7,9,10,11,1,2,3,2,9,5,6,8,9,12,13,4,5,8,7,13,12,6,5,11,10],
    Petersen.Short.atPort ![0,1,12,13,11,10,9,3,2,1,1,2,11,10,12,13,8,7,4,5,3,4,9,6,7,6,5,4,7,8],
    Petersen.Short.atPort ![0,12,13,12,10,9,4,3,2,1,1,2,11,10,11,12,8,7,4,5,3,4,9,6,7,6,5,4,7,8],
    Petersen.Short.atPort ![0,1,11,10,11,12,12,11,10,1,2,3,2,3,9,8,13,14,9,8,5,6,4,5,7,7,5,4,6,5],
    Petersen.Short.atPort ![0,1,2,10,11,12,12,11,10,1,2,3,3,4,9,8,13,14,9,8,5,6,5,6,7,8,5,4,7,6],
    Petersen.Short.atPort ![0,12,11,10,8,7,5,4,2,1,1,2,13,12,9,6,6,7,3,4,4,5,11,12,7,8,4,3,9,10],
    Petersen.Short.atPort ![0,1,2,3,9,8,6,5,3,2,1,11,3,4,10,11,7,8,4,5,12,13,6,7,12,13,9,10,6,5],
    Petersen.Short.atPort ![0,1,2,9,8,7,6,5,3,2,1,11,3,4,10,11,9,8,4,5,12,13,6,7,12,13,9,10,6,5],
    Petersen.Short.atPort ![0,11,10,9,7,6,5,4,2,1,1,2,12,13,8,7,7,8,3,4,4,5,11,10,6,7,9,3,13,12]]


/-- Thirty connected even walks give the exact short-expansion ratio 17/15. -/
theorem seventeen_walks :
    ∃ (a : Fin 30 → Edge → ℕ) (b : Fin 30 → Port → ℕ),
      (∀ j, (∑ i, a j i) = 17 ∧ (∑ p, b j p) = 17) ∧
      (∀ i, (∑ j, a j i) = 34) ∧
      (∀ p, (∑ j, b j p) = 17) ∧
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
    apply Short.connected _ _ (rank j)
    simp only [Rotation.rotor_symm_eq]
    revert j
    decide +kernel

#print axioms seventeen_walks

open FractionalCuts RailBridge RailBridge.Subdivision RailMixture

/-- The thirty walks give load factor 17/15 on each one-step Petersen expansion. -/
theorem seventeen_packing {V : Type} [Fintype V] [DecidableEq V]
    {L : Edge → List V} {r : V} {x : V → V → ℝ}
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, (L i).length = 2)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L rotor c / 2) :
    WalkPacking x 30 (2 * (17 : ℝ)) := by
  obtain ⟨a, b, _, ha, hb, he, hc⟩ := seventeen_walks
  refine walk_budget_of_steps hcover (fun i => by simp [hL i]) hx hv a b
    (fun j e => a j e.1) ?_ ?_ he (fun _ _ => rfl) (fun _ _ h => h) ?_ hc
  · intro e
    exact (ha e.1).le
  · intro p
    exact (hb p).le
  · intro j e f hef _ _
    rcases e with ⟨i, e⟩
    rcases f with ⟨u, f⟩
    simp only at hef
    subst u
    have he := e.isLt
    have hf := f.isLt
    have hl := hL i
    have hef' : e = f := Fin.ext (by omega)
    subst f
    rfl

#print axioms seventeen_packing

end

end Petersen.Seventeen
