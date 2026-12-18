import ArmParity
import RoundedLine

/-!
# A necessary condition for a cut violation

Choose two vertices. Use the cuts that put them on different sides.
The ceiling of the resulting bound applies to each subtour point.
If the same pair works for each cut, the bound includes all the cuts.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {x : V → V → ℝ}

/-- For integer costs, the full path contributes to one ceiling. -/
theorem SubtourFeasible.split_span (hx : SubtourFeasible x) (c : V → V → ℤ)
    (hs : ∀ a b, c a b = c b a) (p : V → ℝ) (S : I → Finset V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ a b, a ≠ b → p a + p b + ∑ i, w i * delta (S i) a b ≤ (c a b : ℝ))
    (s t : V) :
    (⌈2 * (∑ a, p a) + 2 * (∑ i, w i * delta (S i) t s)⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  let z (a : V) := ∑ i, w i * delta (S i) a s
  have hz : z s = 0 := by simp [z,delta]
  have hle (a b : V) : z a - z b ≤ ∑ i, w i * delta (S i) a b := by
    rw [sub_le_iff_le_add]
    unfold z
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (delta_triangle _ _ _ _) (hw i)
  have h := hx.round_line c hs p z (fun a b hab =>
    (add_le_add le_rfl (hle a b)).trans (hb a b hab)) s t
  rw [hz, sub_zero] at h
  exact h

#print axioms SubtourFeasible.split_span
end
end FractionalCuts

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem arms_span (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (L : Multiset (Finset V)) (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (a b : V)
    (hr : k * ((L.card + ∑ v, q v) ⌈/⌉ k) < lengthSum L a b + (∑ v, q v) + k) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) x := by
  let c (i j : V) := (armCost k q L i j : ℤ)
  have h := hx.split_span c (by intro i j; simp only [c,armCost_symm k q L i j])
    (armPotential k q) (fun S : ↥L.toFinset => (S : Finset V))
    (armSplitWeight k L) (by intro i; unfold armSplitWeight; positivity)
    (fun _ _ hij => by simpa only [c,Int.cast_natCast] using arm_dual_bound hk q L he hij) b a
  have hc := length_card L a b
  have hb : k * ((L.card + ∑ v, q v) ⌈/⌉ k) + (L.card - lengthSum L a b) <
      (L.card + ∑ v, q v) + k := by omega
  have hd : 2 * (∑ v, armPotential k q v) +
      2 * ((lengthSum L a b : ℝ) / (2 * k)) =
      ((L.card + ∑ v, q v : ℕ) : ℝ) / k - ((L.card - lengthSum L a b : ℕ) : ℝ) / k := by
    rw [Nat.cast_sub hc,Nat.cast_add,Nat.cast_sum]
    simp only [armPotential,← sum_div]
    have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [c,Int.cast_natCast] at h
  rw [arm_path_weight,hd,armCost_value hx] at h
  exact (ceiling_budget hk hb).trans h

/-- The two vertices lie on opposite sides of each cut. -/
theorem path_arms (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (L : Multiset (Finset V)) (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (a b : V) (hab : ∀ S ∈ L, across S a b = 1) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) x := by
  have hl : lengthSum L a b = L.card := by
    unfold lengthSum
    rw [Multiset.map_congr rfl (show ∀ S ∈ L, across S a b = (fun _ => 1) S from hab)]
    simp
  apply arms_span hx hk q L he a b
  rw [hl,Nat.ceilDiv_eq_add_pred_div]
  have := Nat.mul_div_le (L.card + (∑ v, q v) + k - 1) k
  omega

#print axioms arms_span
#print axioms path_arms
end
end HalfCuts
