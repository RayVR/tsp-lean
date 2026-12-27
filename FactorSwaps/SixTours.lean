import FactorSwaps.SixPrice
import FactorSwaps.Bipartite

/-!
# A strict four-thirds bound through width ten

Use a uniform even subgraph with probability 13/70 and a pair of
complementary factors otherwise. The factors come from one uniform
proper coloring. The law is independent of the metric.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open CycleMixture FractionalCuts TSPRealTours
open scoped Classical

private theorem tiny_row (hn : Fintype.card V < 4) (he : EvenParts g X) (D : Finset E) :
    ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1 ≤ 0 := by
  let P := clusters g (X ∪ D) univ
  have h (A) (ha : A ∈ P.parts) : 2 ≤ A.card := by
    have hp := card_pos.mpr (P.nonempty_of_mem_parts ha)
    obtain ⟨m,hm⟩ := ((part_closed ha).restrict subset_union_left).even he
    omega
  have hh := sum_le_sum h
  rw [P.sum_card_parts,sum_const,smul_eq_mul,card_univ] at hh
  exact sub_nonpos.mpr (by exact_mod_cast (show P.parts.card ≤ 1 by omega))

variable [Nontrivial V]

omit [DecidableEq V] in
private theorem ratio :
    (149/112 - 13/(2800 * Fintype.card V) : ℝ) =
      1 + 2 * (37/224 - 13/(5600 * Fintype.card V)) := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

theorem coloring_budget {a b : ℝ} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∃ k, Proper g k) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hprice : ∀ [Nonempty (Coloring g)] (D : Finset E),
      2*a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ b * (univ \ D).card) :
    PairBudget g (fun _ => b) := by
  letI : Nonempty (Coloring g) := ⟨⟨hc.choose,hc.choose_spec⟩⟩
  let p (_ : Coloring g) := (Fintype.card (Coloring g) : ℝ)⁻¹
  have ht : ∑ k, p k = 1 := by
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_inv_cancel₀ (by positivity)
  exact mixture_budget (X := fun k : Coloring g => firstPair k.val)
    (a := a) (p := p) (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    ha ha' (fun _ => by unfold p; positivity) ht
    (fun k => evenState_of_deg_two (first_two hl k.property)) hprice

theorem coloring_tours {a b : ℝ} (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∃ k, Proper g k) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hprice : ∀ [Nonempty (Coloring g)] (D : Finset E),
      2*a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ b * (univ \ D).card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1 + 2*b) * objective c (graphPoint 4 g) :=
  ⟨hg.feasible hl,(coloring_budget hg hl hc ha ha' hprice).uniform_tours
    r (quartic_joins hg) (CycleMidpoint.quartic_even hg)⟩

/-- The cut condition permits arbitrary intersections of six-cycles and of ten-edge cuts. -/
theorem six_factor_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 6) (hw : Ten.CutBound g) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (149/112 - 13/(2800 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  rw [ratio]
  exact coloring_tours (a := 13/70) r hg (hG.loopless (by decide)) hc
    (by norm_num) (by norm_num) (fun [_] => six_price hg hG hw)

/-- For a bipartite graph the cut sizes alone suffice. The start is arbitrary. -/
theorem bipartite_cut_tours (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hw : Ten.CutBound g) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (149/112 - 13/(2800 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  have hc := OddRing.exists_proper hz hg.degree
  by_cases h : 4 ≤ Fintype.card V
  · exact six_factor_tours r hg hc (bipartite_girth hg hz hw h) hw
  obtain ⟨k,hk⟩ := hc
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  rw [ratio]
  refine ⟨hg.feasible hl,mixture_tours (X := fun _ : Unit => firstPair k)
    (a := 0) (p := fun _ => 1) r (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    le_rfl zero_le_one (fun _ => zero_le_one) (by simp)
    (fun _ => evenState_of_deg_two (first_two hl hk)) ?_⟩
  intro D
  have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 ≤ (37/224 - 13/(5600 * Fintype.card V) : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  simp only [Fintype.sum_unique,mul_zero,zero_mul,zero_add,sub_zero,one_mul,pairExcess]
  exact (add_nonpos (tiny_row (not_le.mp h) (first_even hk) D)
      (tiny_row (not_le.mp h) (other_even hk) D)).trans (mul_nonneg hb (by positivity))

#print axioms six_factor_tours
#print axioms bipartite_cut_tours

end
end RailBridge.FactorSwap
