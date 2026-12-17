import DominoSeparation
import OrientedMix
import DominoCertificate
import DominoComb
import SingleDomino

/-!
# Metric strength of domino parity

All odd families permit arbitrary intersections of their sets.
The same edge table satisfies all their inequalities. Six cities
give exact optima of nine and ten.
-/

namespace Domino
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A gain of one ninth on oriented bounds suffices for all dominoes. -/
theorem of_oriented (hx : SubtourFeasible x)
    (hb : ∀ {J : Type} [Fintype J] {S : J → Finset V} {u : J → ℝ} {C d : V → V → ℝ},
      OrientedBound S u C d → (1+1/9)*(∑ i, u i) ≤ objective d x) :
    Feasible x := by
  apply of_separate hx
  intro J s P H hs ho hsep
  by_cases h : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    norm_num
    exact single_lower hx i P H (hs i (mem_singleton_self _))
  have h3 : 3 ≤ s.card := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨I,hI,A,w,hb',hw⟩ := certificate s P H hs hsep
  have hl := hb hb'
  rw [hw] at hl
  linarith [show (3:ℝ) ≤ s.card by exact_mod_cast h3]

/-- One feasible point gives a factor of 10/9 for all metrics. -/
theorem metric (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ y, Feasible y ∧ ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      (∀ a b d, c a d ≤ c a b + c b d) → objective c y ≤ 10/9 * objective c x := by
  obtain ⟨y,hy,hc,hb⟩ := oriented_mixture hx hn (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)
  rw [show (10:ℝ)/9 = 1+1/9 by norm_num]
  exact ⟨y,of_oriented hy hb,hc⟩

theorem sharp :
    let c := sharpCost (I := Fin 3)
    IsLPOptimum c CombGap.point ∧ objective c CombGap.point = 9 ∧
    IsLeast {p : ℝ | ∃ y, Feasible y ∧ objective c y = p} 10 := by
  obtain ⟨hx,he,_⟩ := metric_combs_sharp (m := 3) le_rfl (by decide)
  norm_num at he
  have hs := (sharp_metric (I := Fin 3)).2.2
  have hl {y : Fin 3 × Bool → Fin 3 × Bool → ℝ} (hy : Feasible y) :
      10 ≤ objective sharpCost y := by
    have h := comb_lower (m := 3) le_rfl (by decide) hy.combs
    norm_num at h
    exact h
  refine ⟨hx,he,?_,?_⟩
  · obtain ⟨y,hy,hc⟩ := metric hx.1 (by decide)
    have hh := hc _ hs.1 hs.2
    rw [he] at hh
    exact ⟨y,hy,by linarith [hl hy]⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hl hy

#print axioms of_oriented
#print axioms metric
#print axioms sharp
end
end Domino
