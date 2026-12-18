import SquarePacking
import SquareColorPoint

/-!
# Three tours from cyclic orders on a graph with three colors

Use a square at each edge of a graph.
The cyclic order at a vertex gives a cycle of direct edges on the rail labels.
Three connected edge sets suffice if each edge belongs to at most two sets.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts

noncomputable section

variable {I V X : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : V × Bool → I) (a : Equiv.Perm (V × Bool))
    (ha : ∀ i j, a.SameCycle i j ↔ d i = d j)
    (color : I → Fin 3) (hd : ∀ v, color (d (v,false)) ≠ color (d (v,true)))
    [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X)
    (hnodup : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)

omit [Nonempty V] [DecidableEq V] in
include ha in
private theorem rotation_constant (f : V × Bool → Bool) (hf : ∀ i, f i = f (a i)) :
    ∃ y : I → Bool, f = y ∘ d := by
  apply (Function.factorsThrough_iff f).mp
  intro i j hij
  obtain ⟨n,hn⟩ := ((ha i j).mpr hij).exists_nat_pow_eq
  have hp (k : ℕ) : f i = f ((a ^ k) i) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,← hf]; exact ih
  rw [← hn]
  exact hp n

include ha hd hnodup hdisj hcover hL in
theorem rotation_square_tours (W : Fin 3 → Finset V)
    (hw : ∀ t, Connected (fun v => (d (v,false), d (v,true))) (W t))
    (hu : ∀ v, ∃ t, v ∉ W t) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = directedSquareValue a r L c) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  let b := ((Equiv.refl V).prodCongr (Equiv.swap false true)).trans a
  have hb (v j) : b (v,j) = a (v,!j) := by cases j <;> rfl
  have hg (i) : color (d (a i)) = color (d i) :=
    congrArg color ((ha _ _).mp (Equiv.Perm.SameCycle.rfl.apply_left))
  refine square_color_point a b hb r L hcover hL hnodup hdisj
    (fun i => color (d i)) hg hd W ?_ hu
  intro t f hf hv i j
  obtain ⟨y,rfl⟩ := rotation_constant d a ha f hf
  exact hw t y hv (d i) (d j)

include ha hd hnodup hdisj hcover hL in
theorem three_cut_square_tours [Fintype I] [DecidableEq I]
    (h3 : ∀ f : I → Bool, (∃ i j, f i ≠ f j) →
      3 ≤ (univ.filter fun v => f (d (v,false)) ≠ f (d (v,true))).card) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = directedSquareValue a r L c) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  haveI : Nonempty I := ⟨d (Classical.arbitrary V,false)⟩
  obtain ⟨W,hw,hu⟩ := square_packing (fun v => (d (v,false), d (v,true))) h3
  exact rotation_square_tours d a ha color hd r L hnodup hdisj hcover hL W hw hu

#print axioms rotation_square_tours
#print axioms three_cut_square_tours

end
end RailBridge
