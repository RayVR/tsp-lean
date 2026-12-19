import ContractedHulls
import ParityCharacter

/-!
# Edge budgets from two contracted tour hulls

A symmetric nonnegative table `x` has two contracted points at a cut `S`.
If the two contracted points are in their tour hulls, `contracted_cut_hulls_four_thirds`
gives a metric tour limit.
Then `ParityCharacter` gives one finite distribution of connected even spanning
multigraphs on ordered pairs.
Each internal ordered pair has a mean load not more than `(2 / 3) * x e.1 e.2`.
Each cut ordered pair has a mean load equal to `x e.1 e.2 / 2`.
Each state with positive weight goes across `S` two times.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Collect all ordered vertex pairs that go across the cut `S`. -/
def cutPairs {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) : Finset (W × W) :=
  univ.filter fun e => decide (e.1 ∈ S) ≠ decide (e.2 ∈ S)

/-- Give the ordered-pair half budget at cut `S` for table `x`.
Internal pairs get `(2 / 3) * x e.1 e.2`, and cut pairs get `x e.1 e.2 / 2`. -/
def cutBudget {W : Type} [DecidableEq W] (S : Finset W) (x : W → W → ℝ) (e : W × W) : ℝ :=
  (x e.1 e.2 / 2) * (if decide (e.1 ∈ S) = decide (e.2 ∈ S) then (4 / 3 : ℝ) else 1)

/-- Give the value of `cutBudget` on an internal ordered pair. -/
theorem cutBudget_internal {W : Type} [DecidableEq W] (S : Finset W) (x : W → W → ℝ)
    {e : W × W} (h : decide (e.1 ∈ S) = decide (e.2 ∈ S)) :
    cutBudget S x e = (2 / 3 : ℝ) * x e.1 e.2 := by
  unfold cutBudget
  rw [if_pos h]
  ring

/-- Give the value of `cutBudget` on a cut ordered pair. -/
theorem cutBudget_cross {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (x : W → W → ℝ)
    {e : W × W} (h : e ∈ cutPairs S) :
    cutBudget S x e = x e.1 e.2 / 2 := by
  unfold cutBudget
  have hne : decide (e.1 ∈ S) ≠ decide (e.2 ∈ S) := (mem_filter.mp h).2
  rw [if_neg hne, mul_one]

/-- Show that the ordered-pair budgets give `4 / 3` of the objective minus `1 / 3` of the
cut cost. -/
theorem hull_budget_sum {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) {x c : W → W → ℝ}
    (hx_sym : ∀ u v, x u v = x v u) (hc_sym : ∀ u v, c u v = c v u) :
    (∑ e : W × W, cutBudget S x e * c e.1 e.2) =
      (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
  have hterm (e : W × W) :
      cutBudget S x e * c e.1 e.2 =
        (4 / 3 : ℝ) * ((1 / 2 : ℝ) * (c e.1 e.2 * x e.1 e.2)) -
          (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (CutObjectives.delta S e.1 e.2 * (x e.1 e.2 * c e.1 e.2))) := by
    unfold cutBudget CutObjectives.delta
    by_cases h : decide (e.1 ∈ S) = decide (e.2 ∈ S)
    · simp [h]
      ring
    · simp [h]
      ring
  have hxc_sym : ∀ u v, x u v * c u v = x v u * c v u := fun u v => by
    rw [hx_sym u v, hc_sym u v]
  rw [sum_congr rfl fun e _ => hterm e, sum_sub_distrib]
  congr 1
  · unfold FractionalCuts.objective
    rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type]
  · rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type]
    change (1 / 3 : ℝ) * FractionalCuts.objective (CutObjectives.delta S) (fun u v => x u v * c u v) =
      (1 / 3 : ℝ) * ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v
    rw [CutObjectives.objective_delta hxc_sym S]
    rfl

/-- Change a nonnegative metric tour budget into one finite distribution of connected even
spanning multigraphs. -/
theorem tour_budget_parity_law {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (r : W) {b : W × W → ℝ} (hb : ∀ e, 0 ≤ b e)
    (htour : TourBudget id r b) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (T F : A → Finset (W × W)),
      (∀ a, 0 ≤ p a) ∧
      (∑ a, p a = 1) ∧
      (∀ a, EvenState id (T a)) ∧
      (∀ a, Connected id (T a ∪ F a)) ∧
      ∀ e : W × W, Use p T e + 2 * Use p F e ≤ b e := by
  have hall : Connected (id : W × W → W × W) univ := fun f hf u v => hf (u, v) (mem_univ _)
  obtain ⟨A, hA, q, T, hq, hq1, heven, hpb⟩ := (metric_iff_parity (g := id) r hall hb).mp htour
  obtain ⟨J, hJ, z, G, hz, hz1, hconn, hcap⟩ := (parity_bounds_completion hall hq).mp hpb
  let p : A × J → ℝ := fun aj => q aj.1 * z aj.2
  let S : A × J → Finset (W × W) := fun aj => T aj.1
  let F : A × J → Finset (W × W) := fun aj => G aj.2 aj.1
  refine ⟨A × J, inferInstance, p, S, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro aj
    exact mul_nonneg (hq aj.1) (hz aj.2)
  · simp only [p, Fintype.sum_prod_type, ← mul_sum, hz1, mul_one, hq1]
  · intro aj
    exact heven aj.1
  · intro aj
    exact hconn aj.2 aj.1
  · intro e
    have hS : Use p S e = Use q T e := by
      unfold Use
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      by_cases he : e ∈ T a
      · simp only [S, p, he, ↓reduceIte, ← mul_sum, hz1, mul_one]
      · simp [S, he]
    have hF : Use p F e = ∑ j, z j * Use q (G j) e := by
      unfold Use
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases he : e ∈ G j a <;> simp [F, p, he, mul_comm]
    rw [hS, hF]
    exact hcap e

/-- Each connected even spanning multigraph crosses a nonempty proper cut `S` at least twice. -/
theorem parity_state_cut_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) (hSne : S.Nonempty) (hSproper : S ≠ univ)
    {T F : Finset (W × W)} (he : EvenState id T) (hc : Connected id (T ∪ F)) :
    2 ≤ (T ∩ cutPairs S).card + 2 * (F ∩ cutPairs S).card := by
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ := not_forall.mp (fun hall => hSproper (eq_univ_of_forall hall))
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  haveI : Nontrivial W := ⟨⟨u, v, huv⟩⟩
  obtain ⟨l, hl, hcost⟩ := parity_completion_tour (g := id) u he hc
  have hle := hcost (CutObjectives.delta S) (CutObjectives.delta_symm S)
    (fun i => by simp [CutObjectives.delta]) (CutObjectives.delta_triangle S)
  obtain ⟨y, hy, _, hyobj⟩ := CutObjectives.tour_point hl
  have hsum (X : Finset (W × W)) :
      (∑ e ∈ X, CutObjectives.delta S e.1 e.2) = ((X ∩ cutPairs S).card : ℝ) := by
    have hfilter : X ∩ cutPairs S = X.filter fun e => decide (e.1 ∈ S) ≠ decide (e.2 ∈ S) := by
      ext e
      simp [cutPairs]
    rw [hfilter, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold CutObjectives.delta
    split_ifs <;> simp
  have h2 : (2 : ℝ) ≤ ((T ∩ cutPairs S).card : ℝ) + 2 * ((F ∩ cutPairs S).card : ℝ) := by
    rw [← hsum T, ← hsum F]
    calc
      (2 : ℝ) ≤ FractionalCuts.cutWeight y S := hy.subtour S ⟨u, hu⟩ hSproper
      _ = FractionalCuts.objective (CutObjectives.delta S) y :=
          (CutObjectives.objective_delta hy.symm S).symm
      _ = TSPRealTours.pathCost (CutObjectives.delta S) u l u :=
          hyobj (CutObjectives.delta S) (CutObjectives.delta_symm S)
      _ ≤ (∑ e ∈ T, CutObjectives.delta S e.1 e.2) +
          2 * ∑ e ∈ F, CutObjectives.delta S e.1 e.2 := hle
  exact_mod_cast h2

/-- At a cut of weight `2`, each state of positive probability crosses twice.
Each ordered pair across the cut has mean load `x e.1 e.2 / 2`. -/
theorem parity_law_exact_cut {W A : Type} [Fintype W] [DecidableEq W] [Fintype A]
    (S : Finset W) {x : W → W → ℝ} (hx_sym : ∀ u v, x u v = x v u)
    (hSne : S.Nonempty) (hSproper : S ≠ univ)
    (hcut : FractionalCuts.cutWeight x S = 2)
    {p : A → ℝ} {T F : A → Finset (W × W)}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (heven : ∀ a, EvenState id (T a)) (hconn : ∀ a, Connected id (T a ∪ F a))
    (hcross : ∀ e ∈ cutPairs S, Use p T e + 2 * Use p F e ≤ x e.1 e.2 / 2) :
    (∀ a, 0 < p a → (T a ∩ cutPairs S).card + 2 * (F a ∩ cutPairs S).card = 2) ∧
    (∀ e ∈ cutPairs S, Use p T e + 2 * Use p F e = x e.1 e.2 / 2) := by
  let crossLoad : A → ℝ := fun a =>
    ((T a ∩ cutPairs S).card : ℝ) + 2 * ((F a ∩ cutPairs S).card : ℝ)
  have hge (a : A) : (2 : ℝ) ≤ crossLoad a := by
    dsimp only [crossLoad]
    exact_mod_cast parity_state_cut_ge_two S hSne hSproper (heven a) (hconn a)
  have hsum_use :
      (∑ e ∈ cutPairs S, (Use p T e + 2 * Use p F e)) = ∑ a, p a * crossLoad a := by
    rw [sum_add_distrib, ← mul_sum, use_sum, use_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [crossLoad]
    ring
  have hsum_x : (∑ e ∈ cutPairs S, x e.1 e.2 / 2) = FractionalCuts.cutWeight x S := by
    rw [← CutObjectives.objective_delta hx_sym S]
    unfold FractionalCuts.objective cutPairs
    rw [sum_filter, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold CutObjectives.delta
    split_ifs <;> ring
  have hlower : (2 : ℝ) ≤ ∑ a, p a * crossLoad a := by
    calc
      (2 : ℝ) = (∑ a, p a) * 2 := by rw [hp1, one_mul]
      _ = ∑ a, p a * 2 := sum_mul _ _ _
      _ ≤ ∑ a, p a * crossLoad a :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hge a) (hp0 a)
  have hupper : (∑ e ∈ cutPairs S, (Use p T e + 2 * Use p F e)) ≤ 2 := by
    calc
      (∑ e ∈ cutPairs S, (Use p T e + 2 * Use p F e))
          ≤ ∑ e ∈ cutPairs S, x e.1 e.2 / 2 := sum_le_sum hcross
      _ = FractionalCuts.cutWeight x S := hsum_x
      _ = 2 := hcut
  have htotal : (∑ a, p a * crossLoad a) = 2 := by linarith [hlower, hupper, hsum_use]
  constructor
  · intro a hpa
    have hdiff0 : (∑ b : A, p b * (crossLoad b - 2)) = 0 := by
      calc
        (∑ b : A, p b * (crossLoad b - 2))
            = (∑ b : A, p b * crossLoad b) - (∑ b : A, p b) * 2 := by
              simp_rw [mul_sub]
              rw [sum_sub_distrib, ← sum_mul]
        _ = 0 := by rw [htotal, hp1]; ring
    have hnonneg : ∀ b ∈ (univ : Finset A), 0 ≤ p b * (crossLoad b - 2) := fun b _ =>
      mul_nonneg (hp0 b) (sub_nonneg.mpr (hge b))
    have hzero := (sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff0 a (mem_univ a)
    have hsub0 : crossLoad a - 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpa)
    have hcross_eq : crossLoad a = 2 := sub_eq_zero.mp hsub0
    dsimp only [crossLoad] at hcross_eq
    exact_mod_cast hcross_eq
  · intro e he
    have hdiff0 : (∑ d ∈ cutPairs S, (x d.1 d.2 / 2 - (Use p T d + 2 * Use p F d))) = 0 := by
      rw [sum_sub_distrib, hsum_x, hcut, hsum_use, htotal, sub_self]
    have hnonneg : ∀ d ∈ cutPairs S, 0 ≤ x d.1 d.2 / 2 - (Use p T d + 2 * Use p F d) :=
      fun d hd => sub_nonneg.mpr (hcross d hd)
    have hzero := (sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff0 e he
    linarith

/-- Show that membership of `contractOutside S x` in the tour hull gives `S.Nonempty`
and `cutWeight x S = 2`. -/
theorem contracted_hull_nonempty_cutWeight {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) {x : W → W → ℝ}
    (hS : contractOutside S x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ S}))) :
    S.Nonempty ∧ FractionalCuts.cutWeight x S = 2 := by
  obtain ⟨I, instI, _, _, p, _, a, b, _, hp1, _, _, hend, _⟩ := tour_hull_shore_law hS
  letI : Fintype I := instI
  have hSne : S.Nonempty := by
    by_contra h
    haveI : IsEmpty I := ⟨fun i => h ⟨(a i).1, (a i).2⟩⟩
    simp at hp1
  have hcut : FractionalCuts.cutWeight x S = 2 := by
    calc
      FractionalCuts.cutWeight x S
          = ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v := rfl
      _ = ∑ u : {w // w ∈ S}, ∑ v ∈ Sᶜ, x u.1 v := (Finset.sum_coe_sort S _).symm
      _ = ∑ u : {w // w ∈ S}, contractOutside S x none (some u) := rfl
      _ = ∑ u : {w // w ∈ S}, expectedEndpoint p a b u :=
          sum_congr rfl fun u _ => (hend u).symm
      _ = 2 := sum_expectedEndpoint hp1 a b
  exact ⟨hSne, hcut⟩

/-- Give one finite distribution of connected even spanning multigraphs from two
contracted tour hulls at cut `S`.
The ordered-pair mean loads obey `cutBudget S x`.
Each state with positive weight goes across `S` two times, and each cut ordered pair has
a mean load equal to `x e.1 e.2 / 2`. -/
theorem hull_budget {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) {x : W → W → ℝ}
    (hx_sym : ∀ u v, x u v = x v u) (hxn : ∀ u v, 0 ≤ x u v)
    (hS : contractOutside S x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ S})))
    (hSc : contractOutside Sᶜ x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ Sᶜ}))) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (T F : A → Finset (W × W)),
      (∀ a, 0 ≤ p a) ∧
      (∑ a, p a = 1) ∧
      (∀ a, EvenState id (T a)) ∧
      (∀ a, Connected id (T a ∪ F a)) ∧
      (∀ e : W × W, Use p T e + 2 * Use p F e ≤ cutBudget S x e) ∧
      (∀ a, 0 < p a → (T a ∩ cutPairs S).card + 2 * (F a ∩ cutPairs S).card = 2) ∧
      (∀ e ∈ cutPairs S, Use p T e + 2 * Use p F e = x e.1 e.2 / 2) := by
  obtain ⟨hSne, hcut⟩ := contracted_hull_nonempty_cutWeight S hS
  obtain ⟨hScne, _⟩ := contracted_hull_nonempty_cutWeight Sᶜ hSc
  obtain ⟨r, hr⟩ := hSne
  obtain ⟨v, hv⟩ := hScne
  have hvnot : v ∉ S := mem_compl.mp hv
  have hSproper : S ≠ univ := fun h => hvnot (h ▸ mem_univ v)
  have hrv : r ≠ v := fun h => hvnot (h ▸ hr)
  haveI : Nontrivial W := ⟨⟨r, v, hrv⟩⟩
  have hb : ∀ e : W × W, 0 ≤ cutBudget S x e := by
    intro e
    unfold cutBudget
    refine mul_nonneg (div_nonneg (hxn e.1 e.2) (by norm_num)) ?_
    split_ifs <;> norm_num
  have htour : TourBudget id r (cutBudget S x) := by
    intro c hcsym hc0 _ hctri
    obtain ⟨l, hl, hcost⟩ :=
      contracted_cut_hulls_four_thirds r S hx_sym hxn hS hSc hcsym hc0 hctri
    refine ⟨l, hl, hcost.trans_eq ?_⟩
    exact (hull_budget_sum S hx_sym hcsym).symm
  obtain ⟨A, hA, p, T, F, hp0, hp1, heven, hconn, hbud⟩ :=
    tour_budget_parity_law r hb htour
  have hcross : ∀ e ∈ cutPairs S, Use p T e + 2 * Use p F e ≤ x e.1 e.2 / 2 := fun e he => by
    rw [← cutBudget_cross S x he]
    exact hbud e
  obtain ⟨htwice, hexact⟩ :=
    parity_law_exact_cut S hx_sym ⟨r, hr⟩ hSproper hcut hp0 hp1 heven hconn hcross
  exact ⟨A, hA, p, T, F, hp0, hp1, heven, hconn, hbud, htwice, hexact⟩

/-- Add the two orientations of each vertex pair in `hull_budget`.
Internal unordered pairs have a mean load not more than `(4 / 3) * x u v`.
Cut unordered pairs have a mean load equal to `x u v`. -/
theorem hull_budget_unordered {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) {x : W → W → ℝ}
    (hx_sym : ∀ u v, x u v = x v u) (hxn : ∀ u v, 0 ≤ x u v)
    (hS : contractOutside S x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ S})))
    (hSc : contractOutside Sᶜ x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ Sᶜ}))) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (T F : A → Finset (W × W)),
      (∀ a, 0 ≤ p a) ∧
      (∑ a, p a = 1) ∧
      (∀ a, EvenState id (T a)) ∧
      (∀ a, Connected id (T a ∪ F a)) ∧
      (∀ u v : W, decide (u ∈ S) = decide (v ∈ S) →
        (Use p T (u, v) + 2 * Use p F (u, v)) +
          (Use p T (v, u) + 2 * Use p F (v, u)) ≤ (4 / 3 : ℝ) * x u v) ∧
      (∀ u v : W, decide (u ∈ S) ≠ decide (v ∈ S) →
        (Use p T (u, v) + 2 * Use p F (u, v)) +
          (Use p T (v, u) + 2 * Use p F (v, u)) = x u v) ∧
      (∀ a, 0 < p a → (T a ∩ cutPairs S).card + 2 * (F a ∩ cutPairs S).card = 2) := by
  obtain ⟨A, hA, p, T, F, hp0, hp1, heven, hconn, hbud, htwice, hexact⟩ :=
    hull_budget S hx_sym hxn hS hSc
  refine ⟨A, hA, p, T, F, hp0, hp1, heven, hconn, ?_, ?_, htwice⟩
  · intro u v huv
    have h1 := hbud (u, v)
    have h2 := hbud (v, u)
    rw [cutBudget_internal S x huv] at h1
    rw [cutBudget_internal S x huv.symm, hx_sym v u] at h2
    linarith
  · intro u v huv
    have h1 := hexact (u, v) (mem_filter.mpr ⟨mem_univ _, huv⟩)
    have h2 := hexact (v, u) (mem_filter.mpr ⟨mem_univ _, Ne.symm huv⟩)
    rw [hx_sym v u] at h2
    linarith

#print axioms hull_budget_sum
#print axioms tour_budget_parity_law
#print axioms parity_state_cut_ge_two
#print axioms parity_law_exact_cut
#print axioms contracted_hull_nonempty_cutWeight
#print axioms hull_budget
#print axioms hull_budget_unordered

end
end RailBridge
