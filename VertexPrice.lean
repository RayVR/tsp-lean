import ExceptRank

/-!
# A vertex price test for a partition into even subgraphs

Each set of vertex prices can have a different division of the edges.
The resulting distribution of tours works for all symmetric metrics.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours

variable {V E D : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype D] [Nonempty D] {g : E → V × V}

/-- The total mass of omissions at each vertex can be one sixth of the number of colors. -/
theorem except_graph_tours (r : V)
    (hcut : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card D ≤ boundary g z)
    {I : Type} [Fintype I] (p : I → ℝ) (T : I × D → Finset E)
    (M : I × D → Finset V)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! d, e ∈ T (i,d))
    (he : ∀ a, EvenState g (T a)) (hc : ∀ a, ConnectedExcept g (T a) (M a))
    (hm : ∀ v, (∑ a : I × D, p a.1 * (if v ∈ M a then (1:ℝ) else 0)) ≤
      (Fintype.card D : ℝ) / 6) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        4 / 3 * objective c (graphPoint (2 * Fintype.card D) g) := by
  have hall : Connected g univ := by
    intro z hz u v
    by_contra h
    have hzero : boundary g z = 0 := sum_eq_zero fun e _ => by simp [jump, hz e (mem_univ e)]
    have h1 := hcut z ⟨u, v, h⟩
    have h2 := Fintype.card_pos (α := D)
    omega
  apply even_partition_tours r hall hp hp1 hu he
  refine except_partition (fun a => hp a.1) hc hm ?_ (fun _ => by norm_num)
  intro P f hf hq
  have hh := count_crossing_edges hcut P f hf hq
  have hr : ((univ.image f).card : ℝ) * Fintype.card D ≤ P.card := by
    rw [mul_comm]
    exact_mod_cast (show Fintype.card D * (univ.image f).card ≤ P.card by
      rw [mul_assoc] at hh
      omega)
  rw [sum_const, nsmul_eq_mul]
  linarith only [hr]

/-- A choice for each set of vertex prices gives one distribution for all metrics. -/
theorem vertex_price_tours (r : V)
    (hcut : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card D ≤ boundary g z)
    (hprice : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ (T : D → Finset E) (M : D → Finset V),
        (∀ e, ∃! d, e ∈ T d) ∧ (∀ d, EvenState g (T d)) ∧
        (∀ d, ConnectedExcept g (T d) (M d)) ∧
        (∑ d, ∑ v ∈ M d, w v) ≤ (Fintype.card D : ℝ) / 6 * ∑ v, w v) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        4 / 3 * objective c (graphPoint (2 * Fintype.card D) g) := by
  classical
  let A := {a : (D → Finset E) × (D → Finset V) //
    (∀ e, ∃! d, e ∈ a.1 d) ∧ (∀ d, EvenState g (a.1 d)) ∧
    (∀ d, ConnectedExcept g (a.1 d) (a.2 d))}
  let L (a : A) (v : V) := ∑ d, if v ∈ a.val.2 d then (1:ℝ) else 0
  have hload (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
      ∃ a, (∑ v, L a v * w v) ≤ ∑ v, (Fintype.card D : ℝ) / 6 * w v := by
    obtain ⟨T, M, ht, he, hc, hle⟩ := hprice w hw
    refine ⟨⟨(T,M),ht,he,hc⟩, ?_⟩
    simp only [L, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm, ← mul_sum]
    simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using hle
  obtain ⟨p,hp,hp1,hM⟩ := load_distribution (b := fun _ => (Fintype.card D : ℝ) / 6) L hload
  refine except_graph_tours r hcut p (fun a => a.1.val.1 a.2) (fun a => a.1.val.2 a.2)
    hp hp1 (fun i => i.property.1) (fun a => a.1.property.2.1 a.2)
    (fun a => a.1.property.2.2 a.2) ?_
  intro v
  rw [Fintype.sum_prod_type]
  simpa only [L, mul_sum] using hM v

#print axioms except_graph_tours
#print axioms vertex_price_tours

end RailBridge

/-!
# A common set of vertices of two components

One component in each color covers the vertex set together with the other.
The two components must have two thirds of the vertex price in common.
-/

namespace RailBridge

open Finset FractionalCuts TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype E] [DecidableEq E] {g : E → V × V}

/-- The two components can change with the vertex prices. No common root is necessary. -/
theorem two_components_tours (r : V)
    (hcut : ∀ z, PathSubtour.Nonconstant z → 4 ≤ boundary g z)
    (hprice : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ (S : Finset E) (A B : Finset V),
        EvenState g S ∧ EvenState g Sᶜ ∧ ConnectedExcept g S Aᶜ ∧
        ConnectedExcept g Sᶜ Bᶜ ∧ A ∪ B = univ ∧
        2 / 3 * (∑ v, w v) ≤ ∑ v ∈ A ∩ B, w v) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  have hcut' : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card Bool ≤ boundary g z := by
    simpa using hcut
  suffices h : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ (T : Bool → Finset E) (M : Bool → Finset V),
        (∀ e, ∃! d, e ∈ T d) ∧ (∀ d, EvenState g (T d)) ∧
        (∀ d, ConnectedExcept g (T d) (M d)) ∧
        (∑ d, ∑ v ∈ M d, w v) ≤ (Fintype.card Bool : ℝ) / 6 * ∑ v, w v by
    simpa using vertex_price_tours r hcut' h
  intro w hw
  obtain ⟨S,A,B,hs,ht,ha,hb,hu,hi⟩ := hprice w hw
  refine ⟨(fun d => if d then Sᶜ else S), (fun d => if d then Bᶜ else Aᶜ),
    fun e => ?_, ?_, ?_, ?_⟩
  · by_cases hx : e ∈ S
    · exact ⟨false, hx, fun d hd => by cases d <;> simp_all⟩
    · exact ⟨true, mem_compl.mpr hx, fun d hd => by cases d <;> simp_all⟩
  · rintro (_ | _)
    · exact hs
    · exact ht
  · rintro (_ | _)
    · exact ha
    · exact hb
  · have hab := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    rw [hu] at hab
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Fintype.card_bool,
      Nat.cast_ofNat]
    linarith only [hab, hi, sum_add_sum_compl A w, sum_add_sum_compl B w]

#print axioms two_components_tours

end RailBridge
