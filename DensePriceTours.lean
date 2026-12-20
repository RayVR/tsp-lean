import LongDebt
import PriceSparsity

/-!
# Necessary conditions for a price violation

Select a maximizer of minimum size.
Its parts contain all their internal edges.
Each group of `t ≥ 2` parts has at most `3t − 4` edges between its parts.
Each larger part satisfies a lower bound on the number of edges that touch each subset.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

/-- Constraints on the free edges at a strict violation of the price test. -/
def CriticalFree (g : E → V × V) (D : Finset E) : Prop :=
  let C := (clusters g D univ).parts
  let L := C.filter fun A => A.card = 1
  (∀ A ∈ C, inside g A ⊆ D) ∧
  (∀ U : Finset V, ∀ P : Finpartition U, P.parts ⊆ C → 2 ≤ P.parts.card →
    (∑ A ∈ P.parts, (border g A).card) + 8 ≤ (border g U).card + 6 * P.parts.card) ∧
  (∀ A ∈ largeFree g D, 3 * A.card ≤ 2 * (inside g A).card ∧
    ∀ U ⊂ A, U.Nonempty → 3 * U.card < 2 * (inside g A \ inside g (A \ U)).card) ∧
  2 * (univ \ D).card + 3 < 3 * (C.card + L.card) ∧
  3 * (C.card - L.card + 1) < 2 * L.card ∧
  (∃ e, (g e).1 ≠ (g e).2 ∧ {(g e).1} ∈ C ∧ {(g e).2} ∈ C)

omit [DecidableEq E] in
private theorem cut_from_stars (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → 6 ≤ (border g S).card) :
    ∀ S : Finset V, S.Nonempty → S ≠ univ → 4 ≤ (border g S).card := by
  intro S hs hsu
  by_cases h : 2 ≤ S.card
  · by_cases h' : 2 ≤ (univ \ S).card
    · exact le_trans (by decide) (h6 S h h')
    have hn : (univ \ S).Nonempty := sdiff_nonempty.mpr
      (fun he => hsu (Subset.antisymm (subset_univ _) he))
    obtain ⟨v, hv⟩ := card_eq_one.mp (show (univ \ S).card = 1 by
      have := card_pos.mpr hn
      omega)
    have hc : border g S = border g (univ \ S) := by ext; simp; tauto
    rw [hc, hv, h4]
  · obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by
      have := card_pos.mpr hs
      omega)
    rw [h4]

theorem critical_free [Nonempty V] (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → 6 ≤ (border g S).card) (hn : 4 ≤ Fintype.card V)
    (hmax : ∀ B, priceExcess g (cycleWeight g) B ≤ priceExcess g (cycleWeight g) D)
    (hmin : ∀ B ⊂ D, priceExcess g (cycleWeight g) B < priceExcess g (cycleWeight g) D)
    (hpos : 0 < priceExcess g (cycleWeight g) D) :
    CriticalFree g D := by
  let C := (clusters g D univ).parts
  let L := C.filter fun A => A.card = 1
  have hw := cycle_law hj
  have hs := star_mass hj h4 h6 hn
  have h6e := fun S h h' => And.intro (h6 S h h') (even_border he S)
  have hv : 2 * (univ \ D).card + 3 < 3 * (C.card + L.card) := by
    by_contra! h
    have hh : 3 * ((C.card : ℝ) + L.card) ≤ 2 * ((univ \ D).card : ℝ) + 3 := by
      exact_mod_cast h
    have hmix := mixed_rank hw D h4 h6e
    dsimp only [C,L] at hh
    dsimp only at hmix
    unfold priceExcess at hpos
    linarith only [hh,hmix,hpos]
  have hc := not_or.mp (fun h => (not_le.mpr hv) (volume_mix D h4 h6e h))
  have hpair : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (border g A ∩ border g B).card ≤ 2 :=
    fun _ ha _ hb hab => peak_parallel hw hmax ha hb hab (cut_from_stars h4 h6)
  refine ⟨fun _ h => peak_full hmax h, fun _ => peak_family hw hmax hpair,
    ?_, hv, lt_of_not_ge hc.1, ?_⟩
  · intro A ha
    obtain ⟨hA,h2⟩ := mem_filter.mp ha
    refine ⟨le_trans (whole_dense hw hs hmin hA h2 (fun _ _ h => idle_pair_cost hj h4 h6 hn h))
      (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)), ?_⟩
    intro U hu hne
    exact lt_of_lt_of_le (touches_dense hw hs hmin hA hu hne)
      (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  · by_contra h
    exact hc.2 fun e he h₁ h₂ => h ⟨e, he, h₁, h₂⟩

open FractionalCuts

theorem tours_of_price_max [Nontrivial V] (r : V) (hj : Joins g univ univ)
    (he : EvenState g univ) (hp : ∀ D, priceExcess g (cycleWeight g) D ≤ 0) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  classical
  let Y : Finset E → Finset E := fun X => if cycleWeight g X = 0 then univ else X
  have hy : ∀ X, EvenState g (Y X) := by
    intro X
    dsimp only [Y]
    split
    · exact he
    · exact weight_even ‹_›
  have hw := cycle_law hj
  have h : ∀ D, ∑ X, cycleWeight g X * pairExcess g D (Y X) ≤
      ∑ _ ∈ univ \ D, (1 : ℝ) / 6 := by
    intro D
    calc
      _ = ∑ X, cycleWeight g X * pairExcess g D X := by
        refine sum_congr rfl fun X _ => ?_
        by_cases h : cycleWeight g X = 0 <;> simp [Y, h]
      _ ≤ _ := by
        let F := fun X => ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1
        change ∑ X, cycleWeight g X * (F X + F (univ \ X)) ≤ _
        simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul]
        rw [opposite_mass he F]
        have hD := hp D
        change 12 * (∑ X, cycleWeight g X * F X) - ((univ \ D).card : ℝ) ≤ 0 at hD
        linarith only [hD]
  obtain ⟨A, _, q, l, hq, hs, hl, hcost⟩ :=
    excess_tours r hj he hw.1 hw.2.1 hy (b := fun _ => 1 / 6) h
  refine ⟨A, inferInstance, q, l, hq, hs, hl, ?_⟩
  intro d cs cz cn ct
  refine (hcost d cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, ← mul_sum]
  push_cast
  ring

/-!
# Small components and the tour bound

Select one positive integer for each free set that meets the density conditions.
A deficit requires a singleton count below that integer.
It must also contain at most seven large free parts.
-/

open FractionalCuts

theorem small_component_tours [Nontrivial V] (r : V)
    (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → 6 ≤ (border g S).card) (hn : 4 ≤ Fintype.card V)
    (htest : ∀ D, CriticalFree g D → ∃ k : ℕ, 1 ≤ k ∧
      3 * (((k : ℝ) + 7) * (loneFree g D).card + k * ((largeFree g D).card : ℝ) +
        (∑ A ∈ univ.filter (fun S => partDebt g D k S ≠ 0),
      mass (cycleWeight g) (fun X => A ∈ (clusters g (X ∪ D) univ).parts) * partDebt g D k A)) ≤
      2 * k * ((univ \ D).card : ℝ) + 24 * k) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨D,hmax,hmin⟩ := least_maximum g (cycleWeight g)
  refine tours_of_price_max r hj he (fun S => (hmax S).trans ?_)
  by_contra! hpos
  obtain ⟨k,hk,hd⟩ := htest D (critical_free hj he h4 h6 hn hmax hmin hpos)
  rw [← debt_as_masses] at hd
  exact (not_le.mpr hpos) (debt_test (cycle_law hj) (star_mass hj h4 h6 hn) hk hd)

theorem long_component_tours [Nontrivial V] (r : V)
    (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → 6 ≤ (border g S).card) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ S : Finset V, 2 ≤ S.card → S.card < 21 → (inside g S).card < S.card)
    (htest : ∀ D, CriticalFree g D →
      24 * (largeFree g D).card ≤ 24 + ∑ B ∈ largeFree g D, (border g B).card) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  refine small_component_tours r hj he h4 h6 hn fun D hD => ⟨21, by decide, ?_⟩
  rw [← debt_as_masses]
  have hw := cycle_law hj
  have hs : (∑ X : Finset E, cycleWeight g X *
      ((∑ A ∈ (clusters g (X ∪ D) univ).parts, partDebt g D 21 A : ℕ) : ℝ)) ≤ 147 * ((largeFree g D).card : ℝ) := by
    conv_rhs => rw [← one_mul (147 * _), ← hw.2.1, sum_mul]
    refine sum_le_sum fun X _ => ?_
    by_cases hx : cycleWeight g X = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 _)
    exact_mod_cast debt_large (weight_even hx) hl hg D
  have hv : 4 * (loneFree g D).card + ∑ B ∈ largeFree g D, (border g B).card ≤
      2 * (univ \ D).card := cut_singleton_volume D h4
  have ha : 2 * (loneFree g D).card + 12 * (largeFree g D).card ≤
      (univ \ D).card + 12 := by have := htest D hD; omega
  have hr : 2 * ((loneFree g D).card : ℝ) + 12 * ((largeFree g D).card : ℝ) ≤
      ((univ \ D).card : ℝ) + 12 := by exact_mod_cast ha
  push_cast at hs ⊢
  linarith only [hs,hr]

#print axioms critical_free
#print axioms small_component_tours
#print axioms long_component_tours


end
end RailBridge.Uniform
