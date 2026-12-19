import ChordFeasible
import ChordInsert
import ChordRelabel
import ChordSubdivision
import MixedFourThirds
import PairFeasible
import PairInsertion

/-!
# Four thirds for cycles from unit chords

The initial point can have triangles and squares.
A unit edge can receive a set of vertices with three internal walks for each parity pattern.
Each insertion increases the length of a fractional cycle by two.
Each unit chord can become a unit path of arbitrary positive length.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A sequence of chord insertions, unit edge substitutions, subdivisions and changes of labels. -/
inductive Expansion (x : V → V → ℝ) :
    {W : Type} → [Fintype W] → [DecidableEq W] → (W → W → ℝ) → Prop where
  | start : Expansion x x
  | chord {W : Type} [Fintype W] [DecidableEq W] {y : W → W → ℝ}
      (prev : Expansion x y) {m a b : W} (h : Corner m a b)
      (ha : y m a = 1/2) (hb : y m b = 1/2) (hu : ∃ u, y m u = 1) :
      Expansion x (expand m a b y (1/2) (1/2) 1)
  | pair {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
      {y : W → W → ℝ} (prev : Expansion x y) {u v : W} (he : y u v = 1)
      {z : U → U → ℝ} (hz : SubtourFeasible z) {a b : U} (hab : z a b = 1)
      {t : Bool → Fin 3 → U → U → ℕ}
      (ht : ThreeStates a b
        (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j) t) :
      Expansion x (insertPair u v a b y
        (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j))
  | subdivide {W : Type} [Fintype W] [DecidableEq W] {y : W → W → ℝ}
      (prev : Expansion x y) {u v : W} (he : y u v = 1) :
      Expansion x (unitSplit y u v)
  | relabel {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
      {y : W → W → ℝ} (prev : Expansion x y) (e : U ≃ W) :
      Expansion x (fun u v => y (e u) (e v))

variable {W : Type} [Fintype W] [DecidableEq W] {y : W → W → ℝ}

/-- A cover with the same number of walks works at each stage. -/
theorem Expansion.transfer (hy : Expansion x y) (hx : SubtourFeasible x)
    {k : ℕ} {f : Fin (3*k) → V → V → ℕ} (hf : Cover x k f) :
    SubtourFeasible y ∧ ∃ g, Cover y k g := by
  induction hy with
  | start => exact ⟨hx,f,hf⟩
  | chord _ h ha hb hu ih =>
    obtain ⟨hs,_,hc⟩ := ih
    exact ⟨h.feasible hs ha hb,hc.insert hs h ha hb hu⟩
  | pair _ he hz hab ht ih =>
    obtain ⟨hs,_,hc⟩ := ih
    exact ⟨insertPair_feasible hs hz he hab, hc.insert_pair hs he
      (fun eq => by rw [eq, hz.diag_zero] at hab; norm_num at hab) ht⟩
  | subdivide _ he ih =>
    obtain ⟨hs,_,hc⟩ := ih
    exact ⟨unitSplit_feasible hs he,hc.subdivide hs he⟩
  | relabel _ e ih =>
    obtain ⟨hs,g,hc⟩ := ih
    exact ⟨HalfCuts.subtourFeasible_relabel e hs,_,hc.relabel e⟩

theorem Expansion.card (hy : Expansion x y) : Fintype.card V ≤ Fintype.card W := by
  induction hy with
  | start => exact le_rfl
  | chord _ _ _ _ _ ih => rw [Fintype.card_sum]; omega
  | pair _ _ _ _ _ ih => rw [Fintype.card_sum]; omega
  | subdivide _ _ ih => rw [Fintype.card_option]; omega
  | relabel _ e ih => rwa [Fintype.card_congr e]

variable {I T : Type} [Fintype I] [Fintype T]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}

/-- The initial point fixes the size of the list for all expansions and all metrics. -/
theorem expanded_tours (h : SquareAxes.Mixed v t x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ ∀ {U : Type} [Fintype U] [DecidableEq U] {z : U → U → ℝ},
      Expansion x z → SubtourFeasible z ∧ ∀ r, EqualTours r z k := by
  obtain ⟨k,hk,f,hf⟩ := h.covered hn
  refine ⟨k,hk,?_⟩
  intro U _ _ z hz
  obtain ⟨hs,g,hg⟩ := hz.transfer h.feasible hf
  have hb : WalkBudget z k := ⟨g,hg.symm,hg.cut,hg.bound⟩
  exact ⟨hs,fun r => hb.equalTours (hn.trans hz.card) r hk⟩

theorem Expansion.four_thirds (hy : Expansion x y) (h : SquareAxes.Mixed v t x)
    (hn : 3 ≤ Fintype.card V) (r : W) (c : W → W → ℝ)
    (hc : ∀ u w, c u w = c w u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u w z, c u z ≤ c u w + c w z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c y := by
  obtain ⟨k,hk,f,hf⟩ := h.covered hn
  obtain ⟨_,g,hg⟩ := hy.transfer h.feasible hf
  have hb : WalkBudget y k := ⟨g,hg.symm,hg.cut,hg.bound⟩
  exact hb.metric (hn.trans hy.card) r hk c hc hz ht

#print axioms Expansion.transfer
#print axioms expanded_tours
#print axioms Expansion.four_thirds

end
end ChordLift
