import SymmetricLimits
import EqualPaths
import PositiveMetrics

/-!
# The two open four-thirds statements

The global statements allow the proof to choose the start of the tour.
The reductions prescribe the start and use at least three cities.
The equivalences below account for the order, the start and the two-city case.
-/

namespace SymmetricLimits

open FractionalCuts TSPRealTours RailBridge.Layers
noncomputable section

/-- The half-integral form of `FourThirdsBound`. The only extra assumption
is that the entries of twice the subtour point are natural numbers. -/
def HalfIntegralBound : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (_ : Nontrivial V)
    (c x : V → V → ℝ),
    (∀ u, c u u = 0) →
    (∀ u v, 0 ≤ c u v) →
    (∀ u v, c u v = c v u) →
    (∀ u v w, c u w ≤ c u v + c v w) →
    SubtourFeasible x →
    (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤ (4 / 3 : ℝ) * objective c x

private theorem anchored_iff (P : ∀ {V : Type}, (V → V → ℝ) → Prop) :
    (∀ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (_ : Nontrivial V)
    (c x : V → V → ℝ),
    (∀ u, c u u = 0) →
    (∀ u v, 0 ≤ c u v) →
    (∀ u v, c u v = c v u) →
    (∀ u v w, c u w ≤ c u v + c v w) →
    SubtourFeasible x →
    P x →
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      P x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) := by
  constructor
  · intro Vbound V f d hn r x hx hp c hs h₀ hcn ht
    let o := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    have hn' : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hx' : @SubtourFeasible V f o.toDecidableEq x := by
      rw [Subsingleton.elim o.toDecidableEq d]
      exact hx
    obtain ⟨a,l,hl,hc⟩ := Vbound V f o hn' c x h₀ hcn hs ht hx' hp
    obtain ⟨m,hm,he⟩ := SelectedCutTours.reanchor r a hl
    exact ⟨m,hm,(he c).trans_le hc⟩
  intro H V f o hn c x h₀ hcn hs ht hx hp
  letI : Fintype V := f
  letI : LinearOrder V := o
  letI : Nontrivial V := hn
  obtain ⟨r,s,hrs⟩ := exists_pair_ne V
  by_cases h : 3 ≤ Fintype.card V
  · exact ⟨r,H V h r x hx hp c hs h₀ hcn ht⟩
  have hn' : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr hn
  obtain ⟨l,hl,he⟩ := two_city_tour (by omega) r hx c hs
  exact ⟨r,l,hl,by linarith [objective_nonneg_of_entries hx hcn]⟩

theorem four_thirds_iff_anchored :
    FourThirdsBound ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) := by
  simpa only [FourThirdsBound,true_implies] using anchored_iff (fun _ => True)

theorem half_integral_iff_anchored :
    HalfIntegralBound ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) :=
  anchored_iff (fun x => (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)))

/-- An arbitrary lower cutoff on the denominators gives the full conjecture. -/
theorem four_thirds_iff_paths (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → PathTest (4/3) d :=
  four_thirds_iff_anchored.trans (metric_iff_paths (by norm_num) b)

/-- Testing denominator two gives precisely the half-integral conjecture. -/
theorem half_integral_iff_paths :
    HalfIntegralBound ↔ PathTest (4/3) 2 := by
  apply half_integral_iff_anchored.trans
  simpa only [Nat.cast_ofNat] using
    fixed_iff_paths (by norm_num : (0 : ℝ) ≤ 4/3) (by decide : 0 < 2)

theorem FourThirdsBound.half (h : FourThirdsBound) : HalfIntegralBound :=
  fun V f o n c x hd hp hs ht hx _ => h V f o n c x hd hp hs ht hx

#print axioms four_thirds_iff_paths
#print axioms half_integral_iff_paths

end
end SymmetricLimits
