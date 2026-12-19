import ParityTour
import ParityMetric
import FractionalCuts

/-!
# Tight shore join for two parity state laws

Two connected parity states on `U` and `V` join into a metric tour on `U ⊕ V`.
The two endpoints on each side can be the same vertex.
An independent product of two probability laws gives a metric tour on `U ⊕ V`.
The cost bound includes the mean internal cost and the mean cross cost.
The last results give four thirds for dense or rank-one cross tables.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Count how many of `a` and `b` are equal to `u`. -/
def endpointCount {W : Type} [DecidableEq W] (a b u : W) : ℝ :=
  (if a = u then 1 else 0) + (if b = u then 1 else 0)

/-- Calculate the expected endpoint count at `u` for the weights `p`. -/
def expectedEndpoint {I : Type*} {W : Type} [Fintype I] [DecidableEq W]
    (p : I → ℝ) (a b : I → W) (u : W) : ℝ :=
  ∑ i, p i * endpointCount (a i) (b i) u

theorem endpointCount_nonneg {W : Type} [DecidableEq W] (a b u : W) :
    0 ≤ endpointCount a b u := by
  unfold endpointCount
  positivity

theorem sum_endpointCount {W : Type} [Fintype W] [DecidableEq W] (a b : W) :
    (∑ u : W, endpointCount a b u) = 2 := by
  unfold endpointCount
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp
  norm_num

theorem expectedEndpoint_nonneg {I : Type*} {W : Type} [Fintype I] [DecidableEq W]
    {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (a b : I → W) (u : W) :
    0 ≤ expectedEndpoint p a b u := by
  unfold expectedEndpoint
  exact sum_nonneg fun i _ => mul_nonneg (hp0 i) (endpointCount_nonneg (a i) (b i) u)

theorem sum_expectedEndpoint {I : Type*} {W : Type} [Fintype I] [Fintype W] [DecidableEq W]
    {p : I → ℝ} (hp1 : ∑ i, p i = 1) (a b : I → W) :
    (∑ u : W, expectedEndpoint p a b u) = 2 := by
  unfold expectedEndpoint
  rw [sum_comm]
  simp_rw [← mul_sum, sum_endpointCount, ← sum_mul, hp1, one_mul]

private theorem exists_pos_le_weighted_sum {I : Type*} [Fintype I]
    {μ f : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    ∃ i, 0 < μ i ∧ f i ≤ ∑ j, μ j * f j := by
  classical
  let S : Finset I := univ.filter fun i => 0 < μ i
  have hS_sum : ∑ j ∈ S, μ j = 1 := by
    rw [← hμ1]
    refine sum_subset (subset_univ S) fun j _ hj => ?_
    have hle : μ j ≤ 0 := not_lt.mp fun h => hj (mem_filter.mpr ⟨mem_univ j, h⟩)
    linarith [hμ0 j]
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hS_sum
    linarith
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := exists_min_image S f hS_ne
  refine ⟨i₀, (mem_filter.mp hi₀S).2, ?_⟩
  have hS_f : ∑ j ∈ S, μ j * f j = ∑ j, μ j * f j := by
    refine sum_subset (subset_univ S) fun j _ hj => ?_
    have hle : μ j ≤ 0 := not_lt.mp fun h => hj (mem_filter.mpr ⟨mem_univ j, h⟩)
    have h0 : μ j = 0 := by linarith [hμ0 j]
    simp [h0]
  calc
    f i₀ = (∑ j ∈ S, μ j) * f i₀ := by rw [hS_sum, one_mul]
    _ = ∑ j ∈ S, μ j * f i₀ := sum_mul _ _ _
    _ ≤ ∑ j ∈ S, μ j * f j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi₀_min j hj) (hμ0 j)
    _ = ∑ j, μ j * f j := hS_f

private theorem metric_nonneg {W : Type} {c : W → W → ℝ}
    (hsym : ∀ x y, c x y = c y x) (h0 : ∀ x, c x x = 0)
    (htri : ∀ x y z, c x z ≤ c x y + c y z) (x y : W) :
    0 ≤ c x y := by
  have h := htri x y x
  rw [h0, hsym y x] at h
  linarith

private theorem endpointCount_cross_sum {U V : Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (c : (U ⊕ V) → (U ⊕ V) → ℝ) (aU bU : U) (aV bV : V) :
    (∑ u : U, ∑ v : V,
      endpointCount aU bU u * endpointCount aV bV v * c (Sum.inl u) (Sum.inr v) / 2) =
      ((c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV)) +
        (c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr aV))) / 2 := by
  have hinner (u : U) :
      (∑ v : V, endpointCount aV bV v * c (Sum.inl u) (Sum.inr v)) =
        c (Sum.inl u) (Sum.inr aV) + c (Sum.inl u) (Sum.inr bV) := by
    unfold endpointCount
    simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
      ite_true]
  have houter (v : V) :
      (∑ u : U, endpointCount aU bU u * c (Sum.inl u) (Sum.inr v)) =
        c (Sum.inl aU) (Sum.inr v) + c (Sum.inl bU) (Sum.inr v) := by
    unfold endpointCount
    simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
      ite_true]
  calc
    (∑ u : U, ∑ v : V,
        endpointCount aU bU u * endpointCount aV bV v * c (Sum.inl u) (Sum.inr v) / 2)
        = (∑ u : U, ∑ v : V,
            endpointCount aU bU u * (endpointCount aV bV v * c (Sum.inl u) (Sum.inr v))) / 2 := by
          simp_rw [← sum_div, mul_assoc]
    _ = (∑ u : U, endpointCount aU bU u *
          ∑ v : V, endpointCount aV bV v * c (Sum.inl u) (Sum.inr v)) / 2 := by
          congr 1
          refine sum_congr rfl fun u _ => (mul_sum _ _ _).symm
    _ = (∑ u : U, endpointCount aU bU u *
          (c (Sum.inl u) (Sum.inr aV) + c (Sum.inl u) (Sum.inr bV))) / 2 := by
          simp_rw [hinner]
    _ = ((∑ u : U, endpointCount aU bU u * c (Sum.inl u) (Sum.inr aV)) +
          ∑ u : U, endpointCount aU bU u * c (Sum.inl u) (Sum.inr bV)) / 2 := by
          simp_rw [mul_add, sum_add_distrib]
    _ = ((c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr aV)) +
          (c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr bV))) / 2 := by
          rw [houter aV, houter bV]
    _ = ((c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV)) +
          (c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr aV))) / 2 := by
          ring

/-- Join one connected parity state on `U` and one on `V` into a metric tour on `U ⊕ V`.
The two endpoints on each side can be the same vertex.
The two bridge edges connect `aU` to `aV` and `bU` to `bV`. -/
theorem glue_parity_states {U V EU EV : Type}
    [Fintype U] [Fintype V] [Fintype EU] [Fintype EV]
    (r : U ⊕ V)
    (gU : EU → U × U) (aU bU : U)
    (gV : EV → V × V) (aV bV : V)
    (heU : ∀ f : U → ZMod 2, (∑ e, (f (gU e).1 + f (gU e).2)) = f aU + f bU)
    (hcU : ∀ f : U → Bool, (∀ e, f (gU e).1 = f (gU e).2) → ∀ x y, f x = f y)
    (heV : ∀ f : V → ZMod 2, (∑ e, (f (gV e).1 + f (gV e).2)) = f aV + f bV)
    (hcV : ∀ f : V → Bool, (∀ e, f (gV e).1 = f (gV e).2) → ∀ x y, f x = f y) :
    ∃ l, TSPRealTours.IsTour r l ∧
      ∀ c : (U ⊕ V) → (U ⊕ V) → ℝ,
        (∀ x y, c x y = c y x) → (∀ x, c x x = 0) →
        (∀ x y z, c x z ≤ c x y + c y z) →
        TSPRealTours.pathCost c r l r ≤
          (∑ e, c (Sum.inl (gU e).1) (Sum.inl (gU e).2)) +
          (∑ e, c (Sum.inr (gV e).1) (Sum.inr (gV e).2)) +
          c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV) := by
  classical
  haveI : Nontrivial (U ⊕ V) := ⟨⟨Sum.inl aU, Sum.inr aV, Sum.inl_ne_inr⟩⟩
  let ends : EU ⊕ EV ⊕ Bool → (U ⊕ V) × (U ⊕ V)
    | .inl e => (Sum.inl (gU e).1, Sum.inl (gU e).2)
    | .inr (.inl e) => (Sum.inr (gV e).1, Sum.inr (gV e).2)
    | .inr (.inr false) => (Sum.inl aU, Sum.inr aV)
    | .inr (.inr true) => (Sum.inl bU, Sum.inr bV)
  have heven (f : U ⊕ V → ZMod 2) :
      (∑ e : EU ⊕ EV ⊕ Bool, (f (ends e).1 + f (ends e).2)) = 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, ends]
    rw [heU (fun u => f (Sum.inl u)), heV (fun v => f (Sum.inr v))]
    calc
      (f (Sum.inl aU) + f (Sum.inl bU)) +
          ((f (Sum.inr aV) + f (Sum.inr bV)) +
            ((f (Sum.inl bU) + f (Sum.inr bV)) + (f (Sum.inl aU) + f (Sum.inr aV))))
          = (f (Sum.inl aU) + f (Sum.inl aU)) + (f (Sum.inl bU) + f (Sum.inl bU)) +
              (f (Sum.inr aV) + f (Sum.inr aV)) + (f (Sum.inr bV) + f (Sum.inr bV)) := by ac_rfl
      _ = 0 := by simp [zmod_two_double]
  have hconn (f : U ⊕ V → Bool)
      (hf : ∀ e : EU ⊕ EV ⊕ Bool, f (ends e).1 = f (ends e).2) :
      ∀ x y : U ⊕ V, f x = f y := by
    have hU : ∀ x y : U, f (Sum.inl x) = f (Sum.inl y) :=
      hcU (f ∘ Sum.inl) fun e => hf (.inl e)
    have hV : ∀ x y : V, f (Sum.inr x) = f (Sum.inr y) :=
      hcV (f ∘ Sum.inr) fun e => hf (.inr (.inl e))
    have hbridge : f (Sum.inl aU) = f (Sum.inr aV) := hf (.inr (.inr false))
    have hall (z : U ⊕ V) : f z = f (Sum.inl aU) := by
      cases z with
      | inl u => exact hU u aU
      | inr v => exact (hV v aV).trans hbridge.symm
    intro x y
    exact (hall x).trans (hall y).symm
  obtain ⟨l, hl, hcost⟩ := parity_tour r ends heven hconn
  refine ⟨l, hl, fun c hsym h0 htri => (hcost c hsym h0 htri).trans_eq ?_⟩
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, ends]
  ring

/-- Join one connected parity state on `U` and one on `V` with the minimum-cost endpoint matching
for `c`. -/
theorem glue_parity_states_min {U V EU EV : Type}
    [Fintype U] [Fintype V] [Fintype EU] [Fintype EV]
    (r : U ⊕ V)
    (gU : EU → U × U) (aU bU : U)
    (gV : EV → V × V) (aV bV : V)
    (heU : ∀ f : U → ZMod 2, (∑ e, (f (gU e).1 + f (gU e).2)) = f aU + f bU)
    (hcU : ∀ f : U → Bool, (∀ e, f (gU e).1 = f (gU e).2) → ∀ x y, f x = f y)
    (heV : ∀ f : V → ZMod 2, (∑ e, (f (gV e).1 + f (gV e).2)) = f aV + f bV)
    (hcV : ∀ f : V → Bool, (∀ e, f (gV e).1 = f (gV e).2) → ∀ x y, f x = f y)
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ x y, c x y = c y x) (h0 : ∀ x, c x x = 0)
    (htri : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (∑ e, c (Sum.inl (gU e).1) (Sum.inl (gU e).2)) +
        (∑ e, c (Sum.inr (gV e).1) (Sum.inr (gV e).2)) +
        min (c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV))
            (c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr aV)) := by
  by_cases hle :
      c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV) ≤
        c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr aV)
  · obtain ⟨l, hl, hcost⟩ := glue_parity_states r gU aU bU gV aV bV heU hcU heV hcV
    refine ⟨l, hl, (hcost c hsym h0 htri).trans_eq ?_⟩
    rw [min_eq_left hle]
    ring
  · have hge :
        c (Sum.inl aU) (Sum.inr bV) + c (Sum.inl bU) (Sum.inr aV) ≤
          c (Sum.inl aU) (Sum.inr aV) + c (Sum.inl bU) (Sum.inr bV) := le_of_not_ge hle
    have heV' : ∀ f : V → ZMod 2, (∑ e, (f (gV e).1 + f (gV e).2)) = f bV + f aV :=
      fun f => (heV f).trans (add_comm _ _)
    obtain ⟨l, hl, hcost⟩ := glue_parity_states r gU aU bU gV bV aV heU hcU heV' hcV
    refine ⟨l, hl, (hcost c hsym h0 htri).trans_eq ?_⟩
    rw [min_eq_right hge]
    ring

/-- Join two independent probability laws of connected parity states on `U` and `V`.
Each root and metric on `U ⊕ V` gives a tour.
Its cost is not more than the expected internal cost plus the expected cross cost. -/
theorem path_law_glue {U V : Type} {I J : Type*} {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ x y, c x y = c y x) (h0 : ∀ x, c x x = 0)
    (htri : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) +
        (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) +
        ∑ u : U, ∑ v : V,
          expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
            c (Sum.inl u) (Sum.inr v) / 2 := by
  let intU : I → ℝ := fun i => ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)
  let intV : J → ℝ := fun j => ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)
  let avgCross : I → J → ℝ := fun i j =>
    ((c (Sum.inl (aU i)) (Sum.inr (aV j)) + c (Sum.inl (bU i)) (Sum.inr (bV j))) +
      (c (Sum.inl (aU i)) (Sum.inr (bV j)) + c (Sum.inl (bU i)) (Sum.inr (aV j)))) / 2
  let μ : I × J → ℝ := fun z => p z.1 * q z.2
  let total : I × J → ℝ := fun z => intU z.1 + intV z.2 + avgCross z.1 z.2
  have hμ0 : ∀ z : I × J, 0 ≤ μ z := fun z => mul_nonneg (hp0 z.1) (hq0 z.2)
  have hμ1 : ∑ z : I × J, μ z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [μ, ← sum_mul_sum, hp1, hq1, one_mul]
  obtain ⟨⟨i₀, j₀⟩, hpos, hle⟩ := exists_pos_le_weighted_sum hμ0 hμ1 (f := total)
  have hp_pos : 0 < p i₀ := by
    by_contra h
    have hz : p i₀ = 0 := le_antisymm (not_lt.mp h) (hp0 i₀)
    simp [μ, hz] at hpos
  have hq_pos : 0 < q j₀ := by
    by_contra h
    have hz : q j₀ = 0 := le_antisymm (not_lt.mp h) (hq0 j₀)
    simp [μ, hz] at hpos
  obtain ⟨l, hl, hmin⟩ :=
    glue_parity_states_min r (gU i₀) (aU i₀) (bU i₀) (gV j₀) (aV j₀) (bV j₀)
      (heU i₀ hp_pos) (hcU i₀ hp_pos) (heV j₀ hq_pos) (hcV j₀ hq_pos) hsym h0 htri
  have hmin_avg :
      min (c (Sum.inl (aU i₀)) (Sum.inr (aV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (bV j₀)))
          (c (Sum.inl (aU i₀)) (Sum.inr (bV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (aV j₀))) ≤
        avgCross i₀ j₀ := by
    unfold avgCross
    linarith [min_le_left
      (c (Sum.inl (aU i₀)) (Sum.inr (aV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (bV j₀)))
      (c (Sum.inl (aU i₀)) (Sum.inr (bV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (aV j₀))),
      min_le_right
      (c (Sum.inl (aU i₀)) (Sum.inr (aV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (bV j₀)))
      (c (Sum.inl (aU i₀)) (Sum.inr (bV j₀)) + c (Sum.inl (bU i₀)) (Sum.inr (aV j₀)))]
  have hexp_intU : (∑ i : I, ∑ j : J, (p i * q j) * intU i) = ∑ i : I, p i * intU i := by
    refine sum_congr rfl fun i _ => ?_
    calc
      (∑ j : J, (p i * q j) * intU i) = (p i * intU i) * ∑ j : J, q j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      _ = p i * intU i := by rw [hq1, mul_one]
  have hexp_intV : (∑ i : I, ∑ j : J, (p i * q j) * intV j) = ∑ j : J, q j * intV j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc
      (∑ i : I, (p i * q j) * intV j) = (∑ i : I, p i) * (q j * intV j) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => by ring
      _ = q j * intV j := by rw [hp1, one_mul]
  have hexp_cross :
      (∑ i : I, ∑ j : J, (p i * q j) * avgCross i j) =
        ∑ u : U, ∑ v : V,
          expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
            c (Sum.inl u) (Sum.inr v) / 2 := by
    have hpt : ∀ i j,
        (p i * q j) * avgCross i j =
          ∑ u : U, ∑ v : V,
            (p i * endpointCount (aU i) (bU i) u) * (q j * endpointCount (aV j) (bV j) v) *
              c (Sum.inl u) (Sum.inr v) / 2 := by
      intro i j
      rw [show avgCross i j =
          ∑ u : U, ∑ v : V,
            endpointCount (aU i) (bU i) u * endpointCount (aV j) (bV j) v *
              c (Sum.inl u) (Sum.inr v) / 2 from
          (endpointCount_cross_sum c (aU i) (bU i) (aV j) (bV j)).symm]
      simp_rw [mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    simp_rw [hpt]
    rw [sum_comm]
    calc
      (∑ j : J, ∑ i : I, ∑ u : U, ∑ v : V,
          (p i * endpointCount (aU i) (bU i) u) * (q j * endpointCount (aV j) (bV j) v) *
            c (Sum.inl u) (Sum.inr v) / 2)
          = ∑ j : J, ∑ u : U, ∑ v : V, ∑ i : I,
              (p i * endpointCount (aU i) (bU i) u) * (q j * endpointCount (aV j) (bV j) v) *
                c (Sum.inl u) (Sum.inr v) / 2 := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_comm
      _ = ∑ u : U, ∑ v : V, ∑ j : J, ∑ i : I,
            (p i * endpointCount (aU i) (bU i) u) * (q j * endpointCount (aV j) (bV j) v) *
              c (Sum.inl u) (Sum.inr v) / 2 := by
            rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_comm
      _ = ∑ u : U, ∑ v : V,
            expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
              c (Sum.inl u) (Sum.inr v) / 2 := by
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            unfold expectedEndpoint
            simp_rw [← sum_div, ← sum_mul, ← mul_sum]
  have hsum_eq :
      (∑ z : I × J, μ z * total z) =
        (∑ i, p i * intU i) + (∑ j, q j * intV j) +
          ∑ u : U, ∑ v : V,
            expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
              c (Sum.inl u) (Sum.inr v) / 2 := by
    rw [Fintype.sum_prod_type]
    simp only [μ, total, mul_add, sum_add_distrib, hexp_intU, hexp_intV, hexp_cross]
  refine ⟨l, hl, ?_⟩
  have htour : TSPRealTours.pathCost c r l r ≤ total (i₀, j₀) := by
    dsimp only [total, intU, intV]
    linarith [hmin, hmin_avg]
  exact htour.trans (hle.trans_eq hsum_eq)

/-- Separate the Held-Karp objective on `U ⊕ V` into two shore sums and one cross sum. -/
theorem objective_sum {U V : Type} [Fintype U] [Fintype V]
    {c x : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hc : ∀ a b, c a b = c b a) (hx : ∀ a b, x a b = x b a) :
    FractionalCuts.objective c x =
      FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)) +
      FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂)) +
      ∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by
  unfold FractionalCuts.objective
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  have hcross_sym :
      (∑ v : V, ∑ u : U, c (Sum.inr v) (Sum.inl u) * x (Sum.inr v) (Sum.inl u)) =
        ∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hc (Sum.inr v) (Sum.inl u), hx (Sum.inr v) (Sum.inl u)]
  rw [hcross_sym]
  ring

/-- Calculate the cut weight of the left shore `U` in `U ⊕ V`. -/
theorem cutWeight_inl {U V : Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (x : (U ⊕ V) → (U ⊕ V) → ℝ) :
    FractionalCuts.cutWeight x (univ.image Sum.inl) =
      ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) := by
  unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
  have hcompl : (univ.image (Sum.inl : U → U ⊕ V))ᶜ = univ.image Sum.inr := by
    ext z
    cases z <;> simp
  rw [hcompl, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_image (fun _ _ _ _ h => Sum.inr.inj h)]

/-- Join two parity state laws on `U` and `V` for a factor `ρ` and a dense cross table. -/
theorem path_law_glue_dense {U V : Type} {I J : Type*} {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a) (ρ : ℝ)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hdense : ∀ u : U, ∀ v : V,
      expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2 ≤
        ρ * x (Sum.inl u) (Sum.inr v))
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hU : (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
      ρ * FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)))
    (hV : (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
      ρ * FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂))) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ ρ * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ :=
    path_law_glue r p gU aU bU q gV aV bV hp0 hp1 hq0 hq1 heU hcU heV hcV hsym h0 htri
  have hcross :
      (∑ u : U, ∑ v : V,
          expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
            c (Sum.inl u) (Sum.inr v) / 2) ≤
        ρ * ∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have hcn : 0 ≤ c (Sum.inl u) (Sum.inr v) := metric_nonneg hsym h0 htri _ _
    have hmul := mul_le_mul_of_nonneg_right (hdense u v) hcn
    linarith
  refine ⟨l, hl, ?_⟩
  rw [objective_sum hsym hx_sym]
  linarith [hcost, hU, hV, hcross]

/-- Join two parity state laws on `U` and `V` for the `4 / 3` bound with a dense cross table. -/
theorem path_law_glue_four_thirds_dense {U V : Type} {I J : Type*}
    {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hdense : ∀ u : U, ∀ v : V,
      expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2 ≤
        (4 / 3 : ℝ) * x (Sum.inl u) (Sum.inr v))
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hU : (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)))
    (hV : (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂))) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x :=
  path_law_glue_dense r hx_sym (4 / 3) p gU aU bU q gV aV bV hp0 hp1 hq0 hq1
    heU hcU heV hcV hdense hsym h0 htri hU hV

/-- Write a tight rank-one cross table as half the product of its two shore marginals. -/
theorem rank_one_cross_eq {U V : Type} [Fintype U] [Fintype V]
    {x : (U ⊕ V) → (U ⊕ V) → ℝ} (α : U → ℝ) (β : V → ℝ)
    (hrank : ∀ u v, x (Sum.inl u) (Sum.inr v) = α u * β v)
    (hcut : (∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v)) = 2) (u : U) (v : V) :
    (∑ v' : V, x (Sum.inl u) (Sum.inr v')) * (∑ u' : U, x (Sum.inl u') (Sum.inr v)) / 2 =
      x (Sum.inl u) (Sum.inr v) := by
  calc
    (∑ v' : V, x (Sum.inl u) (Sum.inr v')) * (∑ u' : U, x (Sum.inl u') (Sum.inr v)) / 2
        = (∑ v' : V, α u * β v') * (∑ u' : U, α u' * β v) / 2 := by simp_rw [hrank]
    _ = (α u * ∑ v' : V, β v') * ((∑ u' : U, α u') * β v) / 2 := by
          rw [← mul_sum, ← sum_mul]
    _ = (α u * β v) * ((∑ u' : U, α u') * (∑ v' : V, β v')) / 2 := by ring
    _ = (α u * β v) * (∑ u' : U, ∑ v' : V, α u' * β v') / 2 := by
          rw [sum_mul_sum]
    _ = (α u * β v) * (∑ u' : U, ∑ v' : V, x (Sum.inl u') (Sum.inr v')) / 2 := by
          simp_rw [← hrank]
    _ = (α u * β v) * 2 / 2 := by rw [hcut]
    _ = x (Sum.inl u) (Sum.inr v) := by rw [hrank]; ring

/-- Join two parity state laws across a tight rank-one cross table.
The tour cost is not more than `4 / 3` of the objective minus `1 / 3` of the cross sum. -/
theorem path_law_glue_four_thirds_rank_one_slack {U V : Type} {I J : Type*}
    {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a)
    (α : U → ℝ) (β : V → ℝ)
    (hrank : ∀ u v, x (Sum.inl u) (Sum.inr v) = α u * β v)
    (hcut : (∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v)) = 2)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hmU : ∀ u : U, expectedEndpoint p aU bU u = ∑ v : V, x (Sum.inl u) (Sum.inr v))
    (hmV : ∀ v : V, expectedEndpoint q aV bV v = ∑ u : U, x (Sum.inl u) (Sum.inr v))
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hU : (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)))
    (hV : (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂))) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by
  obtain ⟨l, hl, hcost⟩ :=
    path_law_glue r p gU aU bU q gV aV bV hp0 hp1 hq0 hq1 heU hcU heV hcV hsym h0 htri
  have hcross_eq :
      (∑ u : U, ∑ v : V,
          expectedEndpoint p aU bU u * expectedEndpoint q aV bV v *
            c (Sum.inl u) (Sum.inr v) / 2) =
        ∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have hprod :
        expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2 =
          x (Sum.inl u) (Sum.inr v) := by
      rw [hmU u, hmV v]
      exact rank_one_cross_eq α β hrank hcut u v
    calc
      expectedEndpoint p aU bU u * expectedEndpoint q aV bV v * c (Sum.inl u) (Sum.inr v) / 2
          = (expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2) *
              c (Sum.inl u) (Sum.inr v) := by ring
      _ = x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by rw [hprod]
      _ = c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v) := by ring
  refine ⟨l, hl, ?_⟩
  rw [objective_sum hsym hx_sym]
  linarith [hcost, hcross_eq, hU, hV]

/-- Join two parity state laws for the `4 / 3` bound across a tight rank-one cross table. -/
theorem path_law_glue_four_thirds_rank_one {U V : Type} {I J : Type*}
    {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a)
    (α : U → ℝ) (β : V → ℝ)
    (hrank : ∀ u v, x (Sum.inl u) (Sum.inr v) = α u * β v)
    (hcut : (∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v)) = 2)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hmU : ∀ u : U, expectedEndpoint p aU bU u = ∑ v : V, x (Sum.inl u) (Sum.inr v))
    (hmV : ∀ v : V, expectedEndpoint q aV bV v = ∑ u : U, x (Sum.inl u) (Sum.inr v))
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hU : (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)))
    (hV : (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
      (4 / 3 : ℝ) * FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂))) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  refine path_law_glue_four_thirds_dense r hx_sym p gU aU bU q gV aV bV
    hp0 hp1 hq0 hq1 heU hcU heV hcV ?_ hsym h0 htri hU hV
  intro u v
  have hprod :
      expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2 =
        x (Sum.inl u) (Sum.inr v) := by
    rw [hmU u, hmV v]
    exact rank_one_cross_eq α β hrank hcut u v
  have hnonneg : 0 ≤ expectedEndpoint p aU bU u * expectedEndpoint q aV bV v / 2 :=
    div_nonneg (mul_nonneg (expectedEndpoint_nonneg hp0 aU bU u)
      (expectedEndpoint_nonneg hq0 aV bV v)) (by norm_num)
  linarith

#print axioms glue_parity_states
#print axioms glue_parity_states_min
#print axioms path_law_glue
#print axioms path_law_glue_dense
#print axioms path_law_glue_four_thirds_dense
#print axioms path_law_glue_four_thirds_rank_one_slack
#print axioms path_law_glue_four_thirds_rank_one

end
end RailBridge
