import CycleMixtures.Average
import CycleMixtures.Levels
import CycleMixtures.Budget

/-!
# A common repair budget from two distributions

Mix a uniform even set with a distribution of marked rows.
The same mixture works for every set of free edges.
Joint connector probabilities give a distribution of tours for all symmetric metrics.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] {X : I → Finset E} {cap : ℝ}
    {p : I → ℝ} {w : V → ℝ} {a b : ℝ}

private theorem uniform_pair (he : EvenState g univ) (D : Finset E)
    (Y : Finset E → Finset E) (hy : ∀ S, cycleWeight g S ≠ 0 → Y S = S) :
    ∑ S, cycleWeight g S * pairExcess g D (Y S) =
      2 * ∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1) := by
  calc
    _ = ∑ S, cycleWeight g S * pairExcess g D S := by
      refine sum_congr rfl fun S _ => ?_
      by_cases h : cycleWeight g S = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hy S h]
    _ = _ := by
      let F := fun S => ((clusters g (S ∪ D) univ).parts.card : ℝ) - 1
      change ∑ S, cycleWeight g S * (F S + F (univ \ S)) = _
      simp only [mul_add,sum_add_distrib]
      rw [opposite_mass he F,two_mul]

variable [Nontrivial V]

/-- Mix complementary pairs with the uniform law. Each edge has the same budget. -/
theorem mixture_budget (hj : Joins g univ univ)
    (he : EvenState g univ) (h0 : 0 ≤ a) (ha : a ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, EvenState g (X i))
    (hprice : ∀ D : Finset E,
      2 * a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ i, p i * pairExcess g D (X i)) ≤ b * (univ \ D).card) :
    PairBudget g (fun _ => b) := by
  classical
  let Y (S : Finset E) := if cycleWeight g S = 0 then univ else S
  have hY (S : Finset E) : EvenState g (Y S) := by
    dsimp only [Y]
    split
    · exact he
    · exact weight_even ‹_›
  have hq := cycle_law hj
  let f : Finset E ⊕ I → Finset E := Sum.elim Y X
  let m : Finset E ⊕ I → ℝ :=
    Sum.elim (fun S => a * cycleWeight g S) (fun i => (1-a) * p i)
  have hn : ∀ i, 0 ≤ m i
    | .inl S => mul_nonneg h0 (hq.1 S)
    | .inr i => mul_nonneg (sub_nonneg.mpr ha) (hp i)
  have hm : ∑ i, m i = 1 := by
    simp only [Fintype.sum_sum_type,m,Sum.elim_inl,Sum.elim_inr,← mul_sum,hq.2.1,ht]
    ring
  have hf : ∀ i, EvenState g (f i)
    | .inl S => hY S
    | .inr i => hx i
  have h (D : Finset E) : ∑ i, m i * pairExcess g D (f i) ≤ ∑ _ ∈ univ \ D, b := by
    simp only [Fintype.sum_sum_type,m,f,Sum.elim_inl,Sum.elim_inr,mul_assoc,
      ← mul_sum,sum_const,nsmul_eq_mul]
    rw [uniform_pair he D Y (fun S hs => if_neg hs)]
    linarith only [hprice D]
  exact ⟨Finset E ⊕ I,inferInstance,m,f,hn,hm,hf,h⟩

theorem mixture_tours (r : V) (hj : Joins g univ univ)
    (he : EvenState g univ) (h0 : 0 ≤ a) (ha : a ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, EvenState g (X i))
    (hprice : ∀ D : Finset E,
      2 * a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ i, p i * pairExcess g D (X i)) ≤ b * (univ \ D).card) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) :=
  (mixture_budget hj he h0 ha hp ht hx hprice).uniform_tours r hj he

/-- The minimum cut to a largest part can pay a common upper bound on each part. -/
theorem Fits.tours_of_charge (r : V) (hfit : Fits g w cap a b)
    (hj : Joins g univ univ)
    (he : EvenState g univ) (h0 : 0 ≤ a) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, EvenState g (X i))
    (hw : ∀ z, 0 ≤ w z)
    (hpay : ∀ D R, R ∈ (clusters g D univ).parts →
      (∀ B ∈ (clusters g D univ).parts.erase R, ∑ v ∈ B, w v ≤ ∑ v ∈ univ \ B, w v) →
      ∑ i, p i * pairExcess g D (X i) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, min cap (∑ z ∈ B, w z)) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) := by
  refine mixture_tours r hj he h0 ha hp ht hx fun D => ?_
  obtain ⟨R,hR,hsmall,hprice⟩ := hfit.price hj he hw h0 ha hb D
  have hcharge := hpay D R hR hsmall
  linarith only [hprice,mul_le_mul_of_nonneg_left hcharge (sub_nonneg.mpr ha)]

/-- Use the marked mass or the sum of the two charges after discounts. -/
theorem Fits.tours {u v : I → V → ℝ} {d e : I → Finset V → ℝ}
    (r : V) (hfit : Fits g w cap a b) (hj : Joins g univ univ)
    (he : EvenState g univ) (h0 : 0 ≤ a) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, EvenState g (X i))
    (hu : ∀ i, Covers g (X i) (u i)) (hv : ∀ i, Covers g (univ \ X i) (v i))
    (hw : ∀ z, ∑ i, p i * (u i z + v i z) ≤ w z)
    (hd : ∀ i, Credit g (X i) (u i) (d i)) (he' : ∀ i, Credit g (univ \ X i) (v i) (e i))
    (hc : ∀ B, (∑ z ∈ B, w z) ≤ ∑ z ∈ univ \ B, w z →
      min (∑ z ∈ B, w z) (∑ i, p i * (2 - d i B - e i B)) ≤ cap) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) := by
  have hw0 (z) : 0 ≤ w z := (sum_nonneg fun i _ => mul_nonneg (hp i)
    (add_nonneg ((hu i).1 z) ((hv i).1 z))).trans (hw z)
  exact hfit.tours_of_charge r hj he h0 ha hb hp ht hx hw0
    fun D _ hR => mean_charge hp hu hv hw hd he' hc D hR

#print axioms Fits.tours

end
end RailBridge.CycleMixture
