import FourCutWalk
import FourComplements
import AtomicPrices
import IntegralLoads
import MatchedTours

/-!
# Vertex prices for a first walk

Use a connected even edge set with at most four edges at each vertex.
Each second visit costs two times the price of the vertex.
-/

namespace RailBridge.Uniform
open Finset FractionalCuts TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

omit [Fintype V] in
private theorem incident_value (g : E → V × V) (X : Finset E) (p : V → ℝ) (v : V) :
    (∑ e ∈ X, if e ∈ border g {v} then p v else 0) =
      ((X ∩ border g {v}).card : ℝ) * p v := by
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

/-- The cost of the selected edges counts the price at each end. -/
theorem border_prices (hl : ∀ e ∈ X, (g e).1 ≠ (g e).2) (p : V → ℝ) :
    (∑ e ∈ X, (p (g e).1 + p (g e).2)) =
      ∑ v, ((X ∩ border g {v}).card : ℝ) * p v := by
  simp_rw [← incident_value]
  rw [sum_comm (s := univ) (t := X)]
  refine sum_congr rfl fun e he => ?_
  have h (v : V) : (if e ∈ border g {v} then p v else 0) =
      (if v = (g e).1 then p v else 0) + (if v = (g e).2 then p v else 0) := by
    have hn := hl e he
    rcases eq_or_ne v (g e).1 with rfl | h₁
    · simp [mem_border,hn,Ne.symm hn]
    rcases eq_or_ne v (g e).2 with rfl | h₂
    · simp [mem_border,hn,Ne.symm hn]
    simp [mem_border,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  simp_rw [h,sum_add_distrib]
  simp

/-- An even connected set of maximum degree four has degree two or four at each vertex. -/
theorem two_visits [Nontrivial V] (he : EvenState g X) (hc : Connected g X)
    (h4 : ∀ v, (X ∩ border g {v}).card ≤ 4) (v : V) :
    (X ∩ border g {v}).card =
      2 + 2 * (if (X ∩ border g {v}).card = 4 then 1 else 0) := by
  obtain ⟨w,hw⟩ := exists_ne v
  have hn : ({v} : Finset V) ≠ univ := fun h =>
    hw (mem_singleton.mp (h.symm ▸ mem_univ w))
  have h := connected_border_pos hc _ (singleton_nonempty v) hn
  obtain ⟨k,hk⟩ := even_inter_border he {v}
  have := h4 v
  split <;> omega

/-- Each price vector can select a different first walk. The list then works for all prices. -/
theorem list_of_first_walks
    (hw : ∀ p : V → ℝ, (∀ v, 0 ≤ p v) →
      ∃ X : Finset E, EvenState g X ∧ Connected g X ∧
        (∀ v, (X ∩ border g {v}).card ≤ 4) ∧
        3 * (∑ v, if (X ∩ border g {v}).card = 4 then p v else 0) ≤ ∑ v, p v) :
    ∃ k : ℕ, 0 < k ∧ ∃ Y : Fin (3*k) → Finset E,
      (∀ j, EvenState g (Y j)) ∧ (∀ j, Connected g (Y j)) ∧
      (∀ j v, (Y j ∩ border g {v}).card ≤ 4) ∧
      ∀ v, (univ.filter fun j => (Y j ∩ border g {v}).card = 4).card ≤ k := by
  classical
  let J := {X : Finset E // EvenState g X ∧ Connected g X ∧
    ∀ v, (X ∩ border g {v}).card ≤ 4}
  let L : J → V → ℕ := fun X v => if (X.val ∩ border g {v}).card = 4 then 1 else 0
  obtain ⟨k,hk,f,hf⟩ := uniform_load 3 (by decide) L (fun _ => 1) (by
    intro p hp
    obtain ⟨X,he,hc,h4,hp'⟩ := hw p hp
    refine ⟨⟨X,he,hc,h4⟩,?_⟩
    simp only [L,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
      Nat.cast_ofNat,← mul_sum]
    linarith)
  exact ⟨k,hk,fun j => (f j).val,fun j => (f j).2.1,fun j => (f j).2.2.1,
    fun j => (f j).2.2.2,fun v => by simpa only [L,card_filter,mul_one] using hf v⟩

#print axioms border_prices
#print axioms list_of_first_walks

end RailBridge.Uniform

/-!
# A common list of tours for all atomic optima on the support

The cost of a first walk at an atomic optimum depends on the second visits.
The prices can change with the optimum. The tours stay the same.
-/

namespace RailBridge.Uniform
open Finset FractionalCuts TSPRealTours Subdivision

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] {g : E → V × V}

/-- Use the mean of the first walks alone. No condition on their complements is necessary. -/
theorem first_walks_at_optima (r : V) {k : ℕ}
    (Y : Fin (3*k) → Finset E)
    (he : ∀ j, EvenState g (Y j)) (hc : ∀ j, Connected g (Y j))
    (h4 : ∀ j v, (Y j ∩ border g {v}).card ≤ 4)
    (hd : ∀ v, (univ.filter fun j => (Y j ∩ border g {v}).card = 4).card ≤ k) :
    ∃ L : Fin (3*k) → List V, (∀ j, IsTour r (L j)) ∧
      ∀ x c : V → V → ℝ, SubtourFeasible x →
        (∀ e, x (g e).1 (g e).2 ≠ 0) →
        (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j t, c i t ≤ c i j + c j t) →
        (∀ z, SubtourFeasible z → objective c x ≤ objective c z) →
        (∀ S, IsTightCut x S → S.card = 1 ∨ Sᶜ.card = 1) →
        (∑ j, pathCost c r (L j) r) ≤ 4 * k * objective c x := by
  choose L ht hl using fun j => even_connected_tour r (he j) (hc j)
  refine ⟨L,ht,?_⟩
  intro x c hx hs hsym hz htri hmin ha
  obtain ⟨p,hp,heq,hcost⟩ := TightPrice.exists_vertex_prices hx hsym htri hmin ha
  have hn (e) : (g e).1 ≠ (g e).2 := by
    intro h
    exact hs e (by rw [h,hx.diag_zero])
  have hbound (v : V) : (∑ j, ((Y j ∩ border g {v}).card : ℝ)) ≤ 8*k := by
    have hd' := hd v
    rw [card_filter] at hd'
    have hb : (∑ j, (Y j ∩ border g {v}).card) ≤ 8*k := by
      rw [sum_congr rfl fun j _ => two_visits (he j) (hc j) (h4 j) v,
        sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    exact_mod_cast hb
  calc
    _ ≤ ∑ j, ∑ v, ((Y j ∩ border g {v}).card : ℝ) * p v := by
      refine sum_le_sum fun j _ => (hl j c hsym hz htri).trans_eq ?_
      rw [← border_prices (fun e _ => hn e)]
      exact sum_congr rfl fun e _ => heq _ _ (hs e)
    _ ≤ ∑ v, 8 * (k : ℝ) * p v := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hbound v) (hp v)
    _ = _ := by rw [← mul_sum,hcost]; ring

#print axioms first_walks_at_optima

end RailBridge.Uniform

/-!
# First walks for all metrics or for all atomic optima

Core cuts and independent second visits give three tours for all metrics.
With vertex prices, the set of metrics is smaller and the list can be longer.
-/

namespace RailBridge.Uniform
open Finset FractionalCuts TSPRealTours Subdivision

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] {g : E → V × V} {X : Finset E}

/-- The three tours of the independent first walk have the common weight one third. -/
theorem independent_equal_tours (r : V) (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g X) (hc : Connected g X) (ho : EvenState g Xᶜ)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (hm : ∀ v ∈ K, (Xᶜ ∩ border g {v}).Nonempty)
    (hmin : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ (Uᶜ : Finset V).card → 6 ≤ (border g U).card)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → Disjoint Xᶜ (border g U) →
      4 ≤ (inside g K ∩ border g U).card) :
    EqualTours r (graphPoint 4 g) 1 := by
  obtain ⟨L,ht,hp⟩ := independent_four_walk r K hne he hc ho hi h4 hm hmin h6 hcut
  refine ⟨L,ht,fun _ => by norm_num,by norm_num [sum_const],?_⟩
  intro c hs hz htri
  rw [graphPoint_cost _ _ _ hs, ← mul_sum]
  norm_num
  linarith [hp c hs hz htri]

/-- A single list suffices for all atomic optima that contain the graph. -/
theorem tours_of_vertex_prices (r : V)
    (hw : ∀ p : V → ℝ, (∀ v, 0 ≤ p v) →
      ∃ X : Finset E, EvenState g X ∧ Connected g X ∧
        (∀ v, (X ∩ border g {v}).card ≤ 4) ∧
        3 * (∑ v, if (X ∩ border g {v}).card = 4 then p v else 0) ≤ ∑ v, p v) :
    ∃ k : ℕ, 0 < k ∧ ∃ L : Fin (3*k) → List V, (∀ j, IsTour r (L j)) ∧
      ∀ x c : V → V → ℝ, SubtourFeasible x →
        (∀ e, x (g e).1 (g e).2 ≠ 0) →
        (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j t, c i t ≤ c i j + c j t) →
        (∀ z, SubtourFeasible z → objective c x ≤ objective c z) →
        (∀ S, IsTightCut x S → S.card = 1 ∨ Sᶜ.card = 1) →
        (∑ j, pathCost c r (L j) r) ≤ 4 * k * objective c x := by
  obtain ⟨k,hk,Y,he,hc,h4,hd⟩ := list_of_first_walks hw
  exact ⟨k,hk,first_walks_at_optima r Y he hc h4 hd⟩

#print axioms independent_equal_tours
#print axioms tours_of_vertex_prices

end RailBridge.Uniform
