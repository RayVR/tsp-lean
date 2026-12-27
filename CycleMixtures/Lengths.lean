import CycleMixtures.Exits

/-!
# Tours from one pair of long factors

The two factors can have different lower bounds on cycle length.
The harmonic mean of these bounds sets the coefficient.
A girth bound supplies both lengths without any choice of factors.
A common length bound permits a discount for the exits of each free part.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {L : ℝ}

/-- The certificate uses the same mass at every vertex of a given row. -/
theorem length_witness (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g L) (hL : 3 ≤ L) {x : E → Bool}
    (hx : EvenState g (color x false)) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hmean : 1/s + 1/t ≤ 2/L)
    (h1 : ∀ A ∈ (clusters g (color x false) univ).parts, s ≤ (A.card : ℝ))
    (h2 : ∀ A ∈ (clusters g (color x true) univ).parts, t ≤ (A.card : ℝ)) :
    Witness g x ((32*L-80)/(51*L-80)) ((8*L-1)/(51*L-80)) := by
  have hd : 0 < 51*L-80 := by linarith
  let u (d : Bool) (_ : V) := if d then 1/t else 1/s
  have hu : ∀ d, Covers g (color x d) (u d) := by
    rintro (_|_)
    · exact unit_charge hs0 h1
    · exact unit_charge ht0 h2
  refine ⟨hg,hl,?_,⟨div_nonneg (by linarith) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩,?_,u,fun _ => 2/L,fun _ _ => 0,2,hu,
    fun _ => hmean,fun i => zero_credit _ _ (hu i).1,?_,hs.fits hg hL⟩
  · rintro (_|_)
    · exact hx
    rw [← other_color]
    exact even_rest (CycleMidpoint.quartic_even hg) hx
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · exact fun _ _ => (min_le_right _ _).trans (by norm_num)

variable [Nontrivial V]

/-- One complementary pair with long components suffices. -/
theorem long_tours (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g L) (hL : 3 ≤ L)
    {X : Finset E} (hx : EvenState g X) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hmean : 1/s + 1/t ≤ 2/L)
    (h1 : ∀ A ∈ (clusters g X univ).parts, s ≤ (A.card : ℝ))
    (h2 : ∀ A ∈ (clusters g (univ \ X) univ).parts, t ≤ (A.card : ℝ)) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-82)/(51*L-80) * objective c (graphPoint 4 g) := by
  let x := fun e => decide (e ∉ X)
  have he : color x false = X := by ext; simp [x,color]
  rw [← he] at hx h1 h2
  rw [other_color] at h2
  have ht := (length_witness hg hl hs hL hx hs0 ht0 hmean h1 h2).tours r
  have h := ratio_eq hL
  rwa [h]

omit [Nontrivial V] in
theorem factor_size {T : Finset E} {A : Finset V}
    (h2 : ∀ q : V → ℕ, (∑ e ∈ T, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (hA : A ∈ (clusters g T univ).parts) :
    A.card ≤ (inside g A).card := by
  have hd := (mem_clusters.mp hA).2.2.2
  rw [across_full] at hd
  have he (e) (h : e ∈ T) : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
    by_contra fun hn => disjoint_left.mp hd h (mem_border.mpr hn)
  have hf : 2 * (T ∩ inside g A).card = 2 * A.card := by
    rw [← show (∑ v, if v ∈ A then 1 else 0 : ℕ) = A.card by simp, ← h2]
    have hT : T ∩ inside g A = T.filter fun e => (g e).1 ∈ A ∧ (g e).2 ∈ A := by
      ext e
      simp [mem_inside]
    rw [hT,card_filter,mul_sum]
    refine sum_congr rfl fun e h => ?_
    by_cases hh : (g e).2 ∈ A <;> simp [he e h,hh]
  exact (show A.card ≤ (T ∩ inside g A).card by omega).trans (card_le_card inter_subset_right)

private theorem girth_factors (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : ∀ A : Finset V, A.Nonempty → (A.card : ℝ) < L → (inside g A).card < A.card) :
    ∃ X : Finset E, (∀ q : V → ℕ, (∑ e ∈ X, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) ∧
      (∀ A ∈ (clusters g X univ).parts, L ≤ (A.card : ℝ)) ∧
      (∀ A ∈ (clusters g (univ \ X) univ).parts, L ≤ (A.card : ℝ)) := by
  obtain ⟨T,hu,_,h2⟩ := quartic_factors hl (hg.regular hl) hg.cuts
  have ht (d : Bool) (A) (hA : A ∈ (clusters g (T d) univ).parts) : L ≤ (A.card : ℝ) :=
    le_of_not_gt fun hlt => not_lt_of_ge (factor_size (h2 d) hA)
      (hG A ((clusters g (T d) univ).nonempty_of_mem_parts hA) hlt)
  have hc : univ \ T false = T true := by
    ext e
    obtain ⟨d,hd,hd'⟩ := hu e
    simp only [mem_sdiff,mem_univ,true_and]
    cases d
    · simp [hd,show e ∉ T true from fun h => by cases hd' true h]
    · simp [hd,show e ∉ T false from fun h => by cases hd' false h]
  exact ⟨T false,h2 false,ht false,by rw [hc]; exact ht true⟩

/-- A graph with no short cycle needs no prescribed rows. -/
theorem girth_tours (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g L) (hL : 3 ≤ L)
    (hG : ∀ A : Finset V, A.Nonempty → (A.card : ℝ) < L → (inside g A).card < A.card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-82)/(51*L-80) * objective c (graphPoint 4 g) := by
  obtain ⟨X,h2,hx,hy⟩ := girth_factors hg hl hG
  exact long_tours r hg hl hs hL (evenState_of_deg_two h2) (s := L) (t := L) (by linarith)
    (by linarith) (by rw [← add_div]; norm_num) hx hy

#print axioms long_tours
#print axioms girth_tours

/-- Count the endpoints outside each free part in each factor. -/
theorem exit_tours (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g (L-5/2)) (hL : 10 ≤ L)
    {X : Finset E} (hx : ∀ q : V → ℕ, (∑ e ∈ X, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (h1 : ∀ A ∈ (clusters g X univ).parts, L ≤ (A.card : ℝ))
    (h2 : ∀ A ∈ (clusters g (univ \ X) univ).parts, L ≤ (A.card : ℝ)) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-202)/(51*L-160) * objective c (graphPoint 4 g) := by
  let x := fun e => decide (e ∉ X)
  have he : color x false = X := by ext; simp [x,color]
  rw [← he] at hx h1 h2
  rw [other_color] at h2
  rw [exit_ratio hL]
  exact (exit_witness hg hl hs hL hx (fun i => by cases i; exact h1; exact h2)).tours r

/-- The girth alone gives the required pair of long factors. -/
theorem girth_exit_tours (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g (L-5/2)) (hL : 10 ≤ L)
    (hG : ∀ A : Finset V, A.Nonempty → (A.card : ℝ) < L → (inside g A).card < A.card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-202)/(51*L-160) * objective c (graphPoint 4 g) := by
  obtain ⟨X,hx,h1,h2⟩ := girth_factors hg hl hG
  exact exit_tours r hg hl hs hL hx h1 h2

theorem strict_exit_ratio (hL : 34 / 3 < L) : (67*L-202)/(51*L-160) < 4/3 :=
  (div_lt_iff₀ (by linarith : 0 < 51*L-160)).mpr (by linarith)

#print axioms exit_tours
#print axioms girth_exit_tours
#print axioms strict_exit_ratio

end
end RailBridge.CycleMixture
