import ShortestTurns
import BoxCovers

/-!
# Approximate covers at two scales

The walks need only pass within distance r of each city.
The permitted error is 2r per city. The maximum support length
is r times s. A choice of arbitrarily large r and s suffices.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

/-- A box with two separated ranges of distances and a uniform subtour point. -/
structure NetBox (d : ℕ) (g : ℕ → ℕ) (r s n : ℕ)
    {W A : Type} [Fintype W] [DecidableEq W] [Fintype A]
    (u : W → A → ℕ) (y : W → W → ℝ) : Prop where
  size : 3 ≤ Fintype.card W
  large : n ≤ Fintype.card W
  multiple : s ∣ Fintype.card W
  dimension : Fintype.card A = (r*s)^2
  axes : Fintype.card A ≤ Fintype.card W
  slow : Fintype.card A ≤ g (Fintype.card W)
  box : ∃ L : ℕ, L ^ Fintype.card A ≤ g (Fintype.card W) * Fintype.card W ∧ ∀ i a, u i a < L
  distinct : Function.Injective u
  feasible : SubtourFeasible y
  uniform : ∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)
  bipartite : ∃ z : W → Bool, ∀ i j, z i = z j → y i j = 0
  gap : ∀ i j, boxDist u i j ≤ 2 ∨ r ≤ boxDist u i j
  steps : ∀ i j, 0 < y i j → boxDist u i j = 1 ∨ r ≤ boxDist u i j ∧ boxDist u i j ≤ r*s
  turns : ShortestTurns y (boxDist u)

/-- Charge the maximum permitted support length for each open walk. -/
def NetAt (d : ℕ) (g : ℕ → ℕ) (r s n : ℕ) : Prop :=
  ∀ (W A : Type) [Fintype W] [DecidableEq W] [Fintype A]
    (u : W → A → ℕ) (y : W → W → ℝ), NetBox d g r s n u y →
    ∃ P : List (List W), (∀ v, ∃ w ∈ P.flatten, boxDist u v w < r) ∧
      (P.map (listCost (fun i j => (boxDist u i j : ℝ)))).sum + (P.length : ℝ) * (r*s) ≤
        4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + 2 * Fintype.card W * (r : ℝ)

/-- Each pair of cities is close or separated by at least r.
The test requires only one pair of scales above each threshold.
The lower bound on the order can depend on the scales. -/
def NetCover (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ r s n : ℕ, t ≤ r ∧ t ≤ s ∧ NetAt d g r s n

variable {d : ℕ} {g : ℕ → ℕ}

theorem BoxCover.net (H : BoxCover d g) : NetCover d g := by
  intro t ht
  refine ⟨t,t,0,le_rfl,le_rfl,?_⟩
  intro W A _ _ _ u y h
  obtain ⟨hw,_,_,ha,hn,hg,⟨L,hv,hr⟩,hi,hy,hu,⟨z,hz⟩,_,he,_⟩ := h
  have hk : t ≤ t*t := Nat.le_mul_of_pos_left _ (by omega)
  have hs (i j) (h : 0 < y i j) : boxDist u i j ≤ t*t :=
    (he i j h).elim (fun h₁ => h₁ ▸ (by omega : 1 ≤ t*t)) And.right
  obtain ⟨P,hP,hl,hc⟩ := H W hw A hn hg L hv u hi hr y hy hu z hz
    (fun i j h => ha ▸ Nat.pow_le_pow_left (hs i j h) 2)
  refine ⟨P,fun v => ⟨v,hP v,?_⟩,?_⟩
  · have h0 : boxDist u v v ≤ 0 := Finset.sup_le fun a _ => by rw [Nat.dist_self]
    omega
  have hlen : P.length * t ≤ Fintype.card W := by
    refine (Nat.mul_le_mul_left _ ?_).trans hl
    rw [ha,sq]
    exact hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hfee : (P.length : ℝ) * (t*t) ≤ Fintype.card W * (t : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right t hlen
  have hN := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
    (by exact_mod_cast (show 1 ≤ t by omega) : (1:ℝ) ≤ t)
  linarith only [hfee,hc,hN,Nat.cast_nonneg (α := ℝ) (Fintype.card W)]

#print axioms BoxCover.net

end
end RailBridge.Layers
