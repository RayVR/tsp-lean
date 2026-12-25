import CompactExact
import DirectedProjection

/-!
# One Hamiltonian cycle with only one potentially costly step in four

The complement consists of disjoint squares. Each square edge is free.
The metric test applies at each ratio. The walk test preserves the multiplier.
-/

namespace RailBridge.Join

open Finset FractionalCuts Subdivision TSPRealTours

/-- A Hamiltonian cycle and squares suffice at each ratio.
Only the steps out of position three can have positive cost. -/
theorem half_iff_square_complement (ρ : ℝ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    ∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ (r : W) (y : W → W → ℝ), SubtourFeasible y →
      (∀ i j, y i j = 0 ∨ y i j = 1 / 2) →
      ∀ (H S : Equiv.Perm W) (a : W → Fin 4),
      (∀ f : W → Bool, (∀ u, f u = f (H u)) → ∀ u v, f u = f v) →
      (∀ u, S (S (S (S u))) = u ∧ S (S u) ≠ u) →
      (∀ u, a (H u) = a u + 1 ∧ a (S u) = a u + 1) →
      (∀ c, (∀ i j, c i j = c j i) →
        objective c y = (∑ u, (c u (H u) + c u (S u))) / 2) →
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        (∀ u, c u (S u) = 0 ∧ (a u ≠ 3 → c u (H u) = 0)) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * ((∑ u, c u (H u)) / 2) := by
  constructor
  · intro h W _ _ hn r y hy hu H S a _ _ _ hc c hs hz hp ht hf
    have hd (i j) : ∃ m : ℕ, (2 : ℝ) * y i j = m := by
      rcases hu i j with he|he
      · exact ⟨0,by norm_num [he]⟩
      · exact ⟨1,by norm_num [he]⟩
    simpa only [hc c hs,fun u => (hf u).1,add_zero] using h W hn r y hy hd c hs hz hp ht
  intro h V _ _ hn r x hx hd c hs hz hp ht
  obtain ⟨W,hW,dW,p,y,_,hw,hsur,hy,hu,_,⟨H,S,a,hH,hS,ha,hc⟩,hcost,_⟩ :=
    compact_walk_iff hn hx hd
  letI : Fintype W := hW
  letI : DecidableEq W := dW
  obtain ⟨b,hb⟩ := hsur r
  let w := fun i j => c (p i) (p j)
  have hsym (i j) : w i j = w j i := hs _ _
  have hf (u) : w u (S u) = 0 ∧ (a u ≠ 3 → w u (H u) = 0) := by
    exact ⟨by simp only [w,(ha u).2.2.1,hz],
      fun hu => by simp only [w,(ha u).2.2.2 hu,hz]⟩
  obtain ⟨l,hl,hle⟩ := h W (by omega) b y hy hu H S a hH hS
    (fun u => ⟨(ha u).1,(ha u).2.1⟩) hc w hsym (fun _ => hz _)
    (fun _ _ => hp _ _) (fun _ _ _ => ht _ _ _) hf
  obtain ⟨l',hl',hproj⟩ := DirectedProjection.exists_shortcut_tour p hsur c ht hl
  rw [hb] at hl' hproj
  refine ⟨l',hl',hproj.trans ?_⟩
  rw [← hcost c hs hz,hc w hsym]
  simpa only [fun u => (hf u).1,add_zero] using hle

#print axioms half_iff_square_complement

/-- At a fixed multiplier, the same class suffices for the edge loads.
There are no port conditions on the walks. -/
theorem fixed_walks_iff_square_complement (k : ℕ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ x : V → V → ℝ, SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) → WalkBudget x k) ↔
    ∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ y : W → W → ℝ, SubtourFeasible y →
      (∀ i j, y i j = 0 ∨ y i j = 1 / 2) →
      ∀ (H S : Equiv.Perm W) (a : W → Fin 4),
      (∀ f : W → Bool, (∀ u, f u = f (H u)) → ∀ u v, f u = f v) →
      (∀ u, S (S (S (S u))) = u ∧ S (S u) ≠ u) →
      (∀ u, a (H u) = a u + 1 ∧ a (S u) = a u + 1) →
      (∀ c, (∀ i j, c i j = c j i) →
        objective c y = (∑ u, (c u (H u) + c u (S u))) / 2) → WalkBudget y k := by
  constructor
  · intro h W _ _ hn y hy hu _ _ _ _ _ _ _
    refine h W hn y hy fun i j => ?_
    rcases hu i j with he|he
    · exact ⟨0,by norm_num [he]⟩
    · exact ⟨1,by norm_num [he]⟩
  intro h V _ _ hn x hx hd
  obtain ⟨W,hW,dW,_,y,_,hw,_,hy,hu,_,⟨H,S,a,hH,hS,ha,hc⟩,_,he⟩ :=
    compact_walk_iff hn hx hd
  letI : Fintype W := hW
  letI : DecidableEq W := dW
  have hb := h W (by omega) y hy hu H S a hH hS (fun u => ⟨(ha u).1,(ha u).2.1⟩) hc
  exact (walk_budget_scale _ _).mpr ((he (3*k) (2*k) (by omega)).mp
    ((walk_budget_scale _ _).mp hb))

#print axioms fixed_walks_iff_square_complement

end RailBridge.Join
