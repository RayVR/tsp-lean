import UniformLift
import SupportExtreme
import SubtourDenominator

/-!
# Metric tour bounds on bipartite points with a single positive weight

For a fixed denominator h, it suffices to test points with a bipartite
support and weights in {0, 1/h}. The same test for all large h covers
all real subtour points.
-/

namespace RailBridge.Join

open Finset FractionalCuts CutObjectives TSPRealTours

noncomputable section

/-- The fixed denominator can be two. The expansion then has 14 cities
for each base city. -/
theorem fixed_denominator_iff (ρ : ℝ) (h : ℕ) (hh : 0 < h) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (h : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    (∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ (r : W) (y : W → W → ℝ), SubtourFeasible y →
      (∀ i j, y i j = 0 ∨ y i j = 1 / (h : ℝ)) →
      ∀ z : W → Bool, (∀ i j, z i = z j → y i j = 0) →
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c y) := by
  constructor
  · intro H W _ _ hn r y hy hu _ _
    apply H W hn r y hy
    intro i j
    rcases hu i j with he|he
    · exact ⟨0, by simp [he]⟩
    · have hp : 0 < (h : ℝ) := by exact_mod_cast hh
      exact ⟨1, by rw [he, Nat.cast_one]; field_simp⟩
  intro H V _ _ hn r x hx hs c hc hd hp ht
  haveI : Nonempty V := ⟨r⟩
  obtain ⟨W,hW,dW,p,y,z,_,honto,hy,hu,hz,hcost⟩ := uniform_lift hx h hh hs
  obtain ⟨R,hR⟩ := honto r
  have hw := hn.trans (Fintype.card_le_of_surjective p honto)
  obtain ⟨l,hl,hle⟩ := H W hw R y hy hu z hz (fun i j => c (p i) (p j))
    (fun _ _ => hc _ _) (fun _ => hd _) (fun _ _ => hp _ _) (fun _ _ _ => ht _ _ _)
  obtain ⟨w, hw, hle'⟩ := DirectedProjection.exists_shortcut_tour p honto c ht hl
  rw [hR] at hw hle'
  rw [hcost c hc hd] at hle
  exact ⟨w, hw, hle'.trans hle⟩

/-- The lower limit on the denominator is arbitrary. -/
theorem metric_iff_uniform_bipartite (ρ : ℝ) (b : ℕ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    (∀ h : ℕ, b < h → ∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ (r : W) (y : W → W → ℝ), SubtourFeasible y →
      (∀ i j, y i j = 0 ∨ y i j = 1 / (h : ℝ)) →
      ∀ z : W → Bool, (∀ i j, z i = z j → y i j = 0) →
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c y) := by
  constructor
  · exact fun H _ _ W _ _ hn r y hy _ _ _ => H W hn r y hy
  intro H V _ _ hn r x hx c hc hd hp ht
  obtain ⟨y, hy, hle, _, _⟩ := extreme_on_support hx (fun i j => ρ * c i j)
  rw [objective_mul, objective_mul] at hle
  obtain ⟨d, hd', _, hscale⟩ := extreme_subtour_denominator hy
  let h := (b+1) * d
  have hh : b < h := lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_right _ hd')
  have hy' (i j : V) : ∃ m : ℕ, (h : ℝ) * y i j = (m : ℝ) := by
    obtain ⟨a, ha⟩ := hscale i j
    exact ⟨(b+1)*a, by rw [show h = (b+1)*d from rfl, Nat.cast_mul, mul_assoc, ha, Nat.cast_mul]⟩
  obtain ⟨l,hl,hl'⟩ := (fixed_denominator_iff ρ h (by omega)).mpr
    (H h hh) V hn r y hy.1 hy' c hc hd hp ht
  exact ⟨l,hl,hl'.trans hle⟩

#print axioms fixed_denominator_iff
#print axioms metric_iff_uniform_bipartite

end
end RailBridge.Join
