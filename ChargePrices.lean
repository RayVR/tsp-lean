import ChargeEdge
import LivePrices

/-!
# Prices from independent marked rows

Four triples give the edge-rank law. Their root directions give the split and
median state masses.
-/

namespace RailBridge.Paired

open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {A B C : V → E}

omit [Fintype V] [DecidableEq E] in
private theorem independent_average {S T : Fin 4 → Option V}
    {M N : Option V → E} {X : Fin 4 → Fin 3 → E → Bool}
    (hX : ∀ j, IndependentTriple g (S j) (T j) M N (X j)) :
    let P := fun _ : Σ _ : Fin 4, Fin 3 => (1 / 3 : ℝ) / 4
    let Y := fun t : Σ _ : Fin 4, Fin 3 => X t.1 t.2
    (∀ t, 0 ≤ P t) ∧ (∑ t, P t = 1) ∧ (∀ t, Parity g (Y t)) ∧
      (∀ v, sep P Y (M v) (N v) = 2 / 3) ∧ (∀ d f, sep P Y d f ≤ 2 / 3) := by
  intro P Y
  have hav (d f) : sep P Y d f = (∑ j, sep (fun _ : Fin 3 => 1 / 3) (X j) d f) / 4 := by
    simp only [sep, rate, P, Y, Fintype.sum_sigma, div_mul_eq_mul_div, ← sum_div]
  refine ⟨fun _ => by norm_num [P], by norm_num [P, Fintype.sum_sigma],
    fun t => (hX t.1).even t.2, ?_, ?_⟩
  · intro v
    rw [hav, sum_congr rfl (fun j _ => (hX j).exact v)]
    norm_num
  · intro d f
    rw [hav]
    have hs := sum_le_sum (s := univ) fun j _ => (hX j).upper d f
    norm_num at hs ⊢
    linarith

private theorem IndependentMarks.split [Nontrivial V] (h : IndependentMarks g)
    (hg : Quartic g) (he : Ports g e) (h6 : SixCuts g)
    (hm : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) :
    EdgeLaw g A B C e (omitState 0) := by
  obtain ⟨b, hb⟩ := he.ends
  let A' : Option V → E := Option.elim' (e 0) A
  let B' : Option V → E := Option.elim' (e 1) B
  have hm' : ∀ v, A' v ∈ star g v ∧ B' v ∈ star g v ∧ A' v ≠ B' v := by
    simpa [A', B'] using he.extend_marks hm 0
  have hadj (j) : (star g none ∩ star g (some (b j))).Nonempty := he.shared (hb j)
  choose X hX using fun j => h none (some (b j)) (by simp) (hadj j) A' B' hm'
  let P := fun _ : Σ _ : Fin 4, Fin 3 => (1 / 3 : ℝ) / 4
  let Y := fun t : Σ _ : Fin 4, Fin 3 => X t.1 t.2
  obtain ⟨hP, hT, hY, hexact, hupper⟩ := independent_average hX
  have hrank : EdgeRank (interior g (b 0)) P Y := by
    exact charge_edge hg he h6 hb (fun j => Or.inl ⟨rfl, rfl⟩)
      (hm' none).1 (hm' none).2.1 hX (b 0)
  have hlive (t) : cutState (Y t ∘ e) ≠ 0 :=
    he.live (hY t) ((hX t.1).live t.2)
  refine ⟨b 0, _, inferInstance, P, Y, hP, hT, hY, hrank, ?_, ?_, ?_⟩
  · intro v
    exact (hexact (some v)).ge
  · intro v
    exact hupper (A v) (C v)
  · exact live_masses he hT hY hlive (fun d _ f _ => hupper d f)

private theorem IndependentMarks.median [Nontrivial V] (h : IndependentMarks g)
    (hg : Quartic g) (he : Ports g e) (h6 : SixCuts g)
    (hm : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (u v : Fin 4)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 2 / 3 ∧ EdgeLaw g A B C e (rootShare u v a b) := by
  have fourth : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ k : Fin 3, ∀ z : Fin 4, z = 0 ∨ z = i ∨ z = j ∨ z = k.succ := by decide
  obtain ⟨k, hk⟩ := fourth u v hu hv huv
  obtain ⟨b, hb⟩ := he.ends
  let A' : Option V → E := Option.elim' (e 0) A
  let B' : Option V → E := Option.elim' (e k.succ) B
  have hm' : ∀ w, A' w ∈ star g w ∧ B' w ∈ star g w ∧ A' w ≠ B' w := by
    simpa [A', B'] using he.extend_marks hm k
  have hadj (j) : (star g (some (b j)) ∩ star g none).Nonempty := by
    rw [inter_comm]
    exact he.shared (hb j)
  choose X hX using fun j => h (some (b j)) none (by simp) (hadj j) A' B' hm'
  let P := fun _ : Σ _ : Fin 4, Fin 3 => (1 / 3 : ℝ) / 4
  let Y := fun t : Σ _ : Fin 4, Fin 3 => X t.1 t.2
  obtain ⟨hP, hT, hY, hexact, hupper⟩ := independent_average hX
  have hrank : EdgeRank (interior g (b 0)) P Y := by
    exact charge_edge hg he h6 hb (fun j => Or.inr ⟨rfl, rfl⟩)
      (hm' none).1 (hm' none).2.1 hX (b 0)
  have hlast (t) (ha : Y t (e 0) = Y t (e k.succ)) :
      ∀ d ∈ star g none, Y t d = Y t (e 0) := by
    exact (hX t.1).last (hm' none).1 (hm' none).2.1 ha
  obtain ⟨a, c, ha, hc, hac, hmass⟩ :=
    median_masses he hP hT hY (hexact none) hlast hu hv huv hk
  refine ⟨a, c, ha, hc, hac, b 0, _, inferInstance, P, Y, hP, hT, hY, hrank, ?_, ?_, hmass⟩
  · intro w
    exact (hexact (some w)).ge
  · intro w
    exact hupper (A w) (C w)

/-- Independent marked rows supply all edge response tests. -/
theorem IndependentMarks.edge [Nontrivial V] (h : IndependentMarks g)
    (hg : Quartic g) (h6 : SixCuts g) : EdgeResponses g := by
  intro A B C hm e he
  have hab (v) := And.intro (hm v).1 (And.intro (hm v).2.1 (hm v).2.2.2.1)
  exact ⟨h.split hg he h6 hab, h.median hg he h6 hab⟩

/-- Independent marked rows supply open prices. -/
theorem IndependentMarks.prices [Nontrivial V] (h : IndependentMarks g)
    (hg : Quartic g) (h6 : SixCuts g) : OpenPrices g :=
  EdgeResponses.prices hg (h.edge hg h6)

open FractionalCuts TSPRealTours in
/-- Each rooted atom can use one of the two criteria.
The same tour distribution works for all metrics. -/
theorem half_tours_of_live_or_independent [Nontrivial V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (h : ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
      Fintype.card (Option W) ≤ Fintype.card V → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
      SixCuts G → TwoLive G ∨ IndependentMarks G) (r : V) :
    ∃ (I : Type) (_ : Fintype I) (q : I → ℝ) (l : I → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c x := by
  refine half_tours_of_prices hx hh ?_ r
  intro W B _ _ _ _ G h₄ hn hg hl h₆
  rcases h G h₄ hn hg hl h₆ with hv | hi
  · exact hv.prices hg h₆
  · haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_option] at h₄
      omega)
    exact hi.prices hg h₆

#print axioms half_tours_of_live_or_independent
#print axioms IndependentMarks.edge
#print axioms IndependentMarks.prices

end
end RailBridge.Paired
