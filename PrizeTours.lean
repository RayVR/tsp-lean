import ExceptRank
import FirstReal

/-!
# A component with a bound on the probability of omission

A sample can have more than one component.
One component must contain all the cities in the specified set.
The component can change with the sample.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype I]

/-- The cost of repairs is at most `2t` times the subtour cost. -/
theorem except_tours (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (p : I → ℝ) (S : I → Finset (V × V)) (M : I → Finset V)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ i, EvenState id (S i)) (hc : ∀ i, ConnectedExcept id (S i) (M i))
    {t : ℝ} (ht : 0 ≤ t) (hm : ∀ v, (∑ i, p i * (if v ∈ M i then (1:ℝ) else 0)) ≤ t) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        objective c (pairLoad p S) + 2 * t * objective c x := by
  apply pair_partition_tours (x := x) r p S hp hp1 he
  refine except_partition hp hc hm ?_ ?_
  · intro P f hf hq
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (subtour_class_weight hx P f hf hq) ht
  · exact fun e => mul_nonneg (div_nonneg (hx.nonneg _ _) (by norm_num)) ht

/-- The specified component contains each city with probability `≥ 5/6`. -/
theorem except_four_thirds (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (p : I → ℝ) (S : I → Finset (V × V)) (M : I → Finset V)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ i, EvenState id (S i)) (hc : ∀ i, ConnectedExcept id (S i) (M i))
    (hm : ∀ v, (∑ i, p i * (if v ∈ M i then (1:ℝ) else 0)) ≤ 1/6)
    (hl : ∀ u v, pairLoad p S u v ≤ x u v) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        4 / 3 * objective c x := by
  obtain ⟨A, hA, q, l, hq, hq1, hl', hcost⟩ :=
    except_tours r hx p S M hp hp1 he hc (by norm_num : (0:ℝ) ≤ 1/6) hm
  refine ⟨A, hA, q, l, hq, hq1, hl', ?_⟩
  intro c hs hz hn htri
  have h0 : objective c (pairLoad p S) ≤ objective c x := by
    unfold objective
    gcongr with u _ v _
    · exact hn _ _
    · exact hl _ _
  exact (hcost c hs hz hn htri).trans (by linarith only [h0])

#print axioms except_tours
#print axioms except_four_thirds

end RailBridge

/-!
# Prices for omitted cities and edges

Edge prices can be arbitrary nonnegative symmetric costs in the test.
The resulting tour distribution applies to all symmetric metrics.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype I]

/-- One even subgraph for each pair of price functions suffices for the tour bound. -/
theorem prize_tours (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hprice : ∀ (w : V → ℝ) (c : V → V → ℝ), (∀ v, 0 ≤ w v) →
      (∀ u v, 0 ≤ c u v) → (∀ u v, c u v = c v u) →
      ∃ (S : Finset (V × V)) (M : Finset V), EvenState id S ∧ ConnectedExcept id S M ∧
        (∑ v ∈ M, w v) + (∑ e ∈ S, c e.1 e.2) ≤ (∑ v, w v) / 6 + objective c x) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        4 / 3 * objective c x := by
  let A := {a : Finset (V × V) × Finset V // EvenState id a.1 ∧ ConnectedExcept id a.1 a.2}
  let L (a : A) : V ⊕ (V × V) → ℝ := Sum.elim
    (fun v => if v ∈ a.val.2 then 1 else 0)
    (fun e => (if e ∈ a.val.1 then 1 else 0) + (if e.swap ∈ a.val.1 then 1 else 0))
  let B : V ⊕ (V × V) → ℝ := Sum.elim (fun _ => 1/6) (fun e => x e.1 e.2)
  have hload (p : V ⊕ (V × V) → ℝ) (hp : ∀ e, 0 ≤ p e) :
      ∃ a, (∑ e, L a e * p e) ≤ ∑ e, B e * p e := by
    let w (v : V) := p (.inl v)
    let d (e : V × V) := p (.inr e)
    let c (u v : V) := d (u,v) + d (v,u)
    obtain ⟨S,M,he,hc,h⟩ := hprice w c (fun _ => hp _) (fun _ _ => add_nonneg (hp _) (hp _))
      (fun _ _ => add_comm _ _)
    refine ⟨⟨(S,M),he,hc⟩, ?_⟩
    have hswap : (∑ e : V × V, (if e.swap ∈ S then (1:ℝ) else 0) * d e) =
        ∑ e : V × V, (if e ∈ S then (1:ℝ) else 0) * d e.swap := by
      exact Fintype.sum_equiv (Equiv.prodComm V V) _ _ (fun _ => rfl)
    have hobj : objective c x = ∑ e : V × V, x e.1 e.2 * d e := by
      have hsym : (∑ u, ∑ v, d (v,u) * x u v) = ∑ u, ∑ v, d (u,v) * x u v := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hx.symm i j]
      simp only [objective, c, add_mul, sum_add_distrib, hsym, Fintype.sum_prod_type]
      rw [show (∑ u, ∑ v, x u v * d (u,v)) = ∑ u, ∑ v, d (u,v) * x u v from
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _]
      ring
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [L, B, Sum.elim_inl, Sum.elim_inr, add_mul, sum_add_distrib, ← mul_sum]
    unfold d at hswap hobj
    rw [hswap, ← hobj]
    simpa only [w,c,d,Prod.swap,one_div,div_eq_mul_inv,ite_mul,one_mul,zero_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib, mul_comm (6:ℝ)⁻¹] using h
  obtain ⟨p, hp, hp1, hL⟩ := load_distribution (b := B) L hload
  refine except_four_thirds r hx p (fun a => a.val.1) (fun a => a.val.2) hp hp1
    (fun a => a.property.1) (fun a => a.property.2) ?_ ?_
  · intro v
    exact hL (.inl v)
  · intro u v
    simpa only [L, B, Sum.elim_inr, Prod.swap_prod_mk, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib, pairLoad, Use] using hL (.inr (u,v))

#print axioms prize_tours

end RailBridge
