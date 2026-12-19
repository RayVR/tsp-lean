import PairPadding
import PairContractionStep
import RelabelPoint

open scoped BigOperators

/-!
# Contraction of disjoint pairs

The vertices in `A` index pairs. Each vertex in `B` is a single city.
The proof replaces each single city with two copies at distance zero.
The minimum rung cost is then zero.
A metric shortcut removes the copies after the lift.
-/

namespace PairMeanCost

open Finset FractionalCuts TSPRealTours

section PartialMatching

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Imbalance of an actual pair `a` against all other pairs in `A` and all singletons in `B`. -/
noncomputable def partialImbalance (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) : ℝ :=
  (∑ a' ∈ univ.erase a,
    |(∑ t : Bool, x (Sum.inl (a, false)) (Sum.inl (a', t))) -
      (∑ t : Bool, x (Sum.inl (a, true)) (Sum.inl (a', t)))| / 2) +
  ∑ b : B,
    |x (Sum.inl (a, false)) (Sum.inr b) - x (Sum.inl (a, true)) (Sum.inr b)| / 2

/-- The padded imbalance of an actual pair `a` is equal to `partialImbalance x a`. -/
theorem imbalance_padPoint_inl_eq_partialImbalance
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) :
    imbalance (padPoint x) (Sum.inl a) = partialImbalance x a :=
  imbalance_padPoint_inl x a

/-- Each subtour-feasible table `x` on `(A × Bool) ⊕ B` gives one subtour-feasible table `z`
on `A ⊕ B` for all metrics `c`.
Each four-thirds tour on this quotient gives a tour with an explicit cost bound. -/
theorem exists_partial_contracted_tour_credit [Nonempty B] [Nontrivial (A ⊕ B)]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ} (hx : SubtourFeasible x) :
    ∃ z : A ⊕ B → A ⊕ B → ℝ, SubtourFeasible z ∧
      ∀ (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ),
        (∀ u v, c u v = c v u) →
        (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        ∀ (r₀ : A ⊕ B) (l₀ : List (A ⊕ B)),
          IsTour r₀ l₀ →
          pathCost (meanDist (padCost c)) r₀ l₀ r₀ ≤
            (4 / 3 : ℝ) * objective (meanDist (padCost c)) z →
          ∀ root : (A × Bool) ⊕ B,
            ∃ l : List ((A × Bool) ⊕ B), IsTour root l ∧
              pathCost c root l root ≤
                (4 / 3 : ℝ) * objective c x -
                  (1 / 3 : ℝ) *
                    ∑ a : A,
                      (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 -
                        4 * partialImbalance x a) *
                        c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
  obtain ⟨z, hz, hstep⟩ := exists_contracted_tour_credit (padPoint_subtourFeasible hx)
  refine ⟨z, hz, fun c hcsym hzero hctri r₀ l₀ ht₀ hql root => ?_⟩
  obtain ⟨t, ht, hcost⟩ := hstep (padCost c)
    (padCost_symm hcsym) (padCost_diag hzero) (padCost_triangle hctri)
    r₀ l₀ ht₀ hql (padLift root)
  obtain ⟨l, hl, hshort⟩ :=
    DirectedProjection.exists_shortcut_tour padProj padProj_surjective c hctri ht
  rw [padProj_padLift root] at hl hshort
  have hobj : objective (padCost c) (padPoint x) = objective c x :=
    objective_padCost_padPoint hzero hx.diag_zero
  have hcred :
      (∑ i : A ⊕ B,
        (4 * padPoint x (i, false) (i, true) - 3 - 4 * imbalance (padPoint x) i) *
          padCost c (i, false) (i, true)) =
      ∑ a : A,
        (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 - 4 * partialImbalance x a) *
          c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
    rw [creditSum_padPoint hzero]
    refine sum_congr rfl fun a _ => ?_
    rw [imbalance_padPoint_inl_eq_partialImbalance]
  have hinf :
      (univ.inf' univ_nonempty fun i : A ⊕ B => padCost c (i, false) (i, true)) = 0 :=
    inf_rung_padCost_eq_zero hcsym hzero hctri
  change pathCost c root l root ≤ pathCost (padCost c) (padLift root) t (padLift root) at hshort
  rw [hobj, hcred, hinf] at hcost
  exact ⟨l, hl, by linarith⟩

/-- The four-thirds assumption on the quotient gives a tour with a sum of credits for the pairs. -/
theorem exists_partial_tour_credit [Nonempty B] [Nontrivial (A ⊕ B)]
    (hsmall : ∀ (z : A ⊕ B → A ⊕ B → ℝ), SubtourFeasible z →
      ∀ (d : A ⊕ B → A ⊕ B → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : A ⊕ B, ∃ l : List (A ⊕ B),
          IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (root : (A × Bool) ⊕ B) :
    ∃ l : List ((A × Bool) ⊕ B), IsTour root l ∧
      pathCost c root l root ≤
        (4 / 3 : ℝ) * objective c x -
          (1 / 3 : ℝ) *
            ∑ a : A,
              (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 -
                4 * partialImbalance x a) *
                c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
  obtain ⟨z, hz, hstep⟩ := exists_partial_contracted_tour_credit hx
  have hpsym := padCost_symm hcsym
  have hpzero := padCost_diag hzero
  have hptri := padCost_triangle hctri
  obtain ⟨r₀, l₀, ht₀, hql⟩ := hsmall z hz (meanDist (padCost c))
    (meanDist_symm hpsym) (meanDist_diag hpsym hpzero hptri) (meanDist_triangle hptri)
  exact hstep c hcsym hzero hctri r₀ l₀ ht₀ hql root

/-- With nonnegative total credit, four thirds on the quotient gives four thirds on the larger instance. -/
theorem exists_partial_tour_four_thirds_of_credit [Nonempty B] [Nontrivial (A ⊕ B)]
    (hsmall : ∀ (z : A ⊕ B → A ⊕ B → ℝ), SubtourFeasible z →
      ∀ (d : A ⊕ B → A ⊕ B → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : A ⊕ B, ∃ l : List (A ⊕ B),
          IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (hcred : 0 ≤ ∑ a : A,
      (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 -
        4 * partialImbalance x a) *
        c (Sum.inl (a, false)) (Sum.inl (a, true)))
    (root : (A × Bool) ⊕ B) :
    ∃ l : List ((A × Bool) ⊕ B), IsTour root l ∧
      pathCost c root l root ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨l, hl, hcost⟩ := exists_partial_tour_credit hsmall hcsym hzero hctri hx root
  exact ⟨l, hl, by linarith⟩

/-- A bound on each pair gives the result from the smaller instance. -/
theorem exists_partial_tour_four_thirds_of_pointwise [Nonempty B] [Nontrivial (A ⊕ B)]
    (hsmall : ∀ (z : A ⊕ B → A ⊕ B → ℝ), SubtourFeasible z →
      ∀ (d : A ⊕ B → A ⊕ B → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : A ⊕ B, ∃ l : List (A ⊕ B),
          IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (hpt : ∀ a : A,
      (3 / 4 : ℝ) + partialImbalance x a ≤ x (Sum.inl (a, false)) (Sum.inl (a, true)))
    (root : (A × Bool) ⊕ B) :
    ∃ l : List ((A × Bool) ⊕ B), IsTour root l ∧
      pathCost c root l root ≤ (4 / 3 : ℝ) * objective c x := by
  refine exists_partial_tour_four_thirds_of_credit hsmall hcsym hzero hctri hx ?_ root
  refine sum_nonneg fun a _ => mul_nonneg (by linarith [hpt a]) ?_
  linarith [hctri (Sum.inl (a, false)) (Sum.inl (a, true)) (Sum.inl (a, false)),
    hzero (Sum.inl (a, false)), hcsym (Sum.inl (a, true)) (Sum.inl (a, false))]

/-- If the quotient satisfies four thirds, a counterexample must have negative total credit.
Some pair with positive cost violates the bound. -/
theorem exists_violating_partial_pair_of_counterexample [Nonempty B] [Nontrivial (A ⊕ B)]
    (hsmall : ∀ (z : A ⊕ B → A ⊕ B → ℝ), SubtourFeasible z →
      ∀ (d : A ⊕ B → A ⊕ B → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : A ⊕ B, ∃ l : List (A ⊕ B),
          IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (root : (A × Bool) ⊕ B)
    (hce : ∀ l : List ((A × Bool) ⊕ B), IsTour root l →
      (4 / 3 : ℝ) * objective c x < pathCost c root l root) :
    ∃ a : A,
      0 < c (Sum.inl (a, false)) (Sum.inl (a, true)) ∧
        x (Sum.inl (a, false)) (Sum.inl (a, true)) < (3 / 4 : ℝ) + partialImbalance x a := by
  by_contra hall
  push_neg at hall
  have hcred :
      0 ≤ ∑ a : A,
        (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 -
          4 * partialImbalance x a) *
          c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
    refine sum_nonneg fun a _ => ?_
    have hnn : 0 ≤ c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
      linarith [hctri (Sum.inl (a, false)) (Sum.inl (a, true)) (Sum.inl (a, false)),
        hzero (Sum.inl (a, false)), hcsym (Sum.inl (a, true)) (Sum.inl (a, false))]
    rcases eq_or_lt_of_le hnn with hc0 | hcpos
    · rw [← hc0, mul_zero]
    · exact mul_nonneg (by linarith [hall a hcpos]) hnn
  obtain ⟨l, hl, hcost⟩ :=
    exists_partial_tour_four_thirds_of_credit hsmall hcsym hzero hctri hx hcred root
  linarith [hce l hl]

end PartialMatching

section SingleEdge

private def singleEdgeEquiv {W : Type} [DecidableEq W] {u v : W} (huv : u ≠ v) :
    (Unit × Bool) ⊕ {w : W // w ≠ u ∧ w ≠ v} ≃ W where
  toFun
    | Sum.inl ((), false) => u
    | Sum.inl ((), true) => v
    | Sum.inr w => w.1
  invFun w :=
    if hwu : w = u then Sum.inl ((), false)
    else if hwv : w = v then Sum.inl ((), true)
    else Sum.inr ⟨w, hwu, hwv⟩
  left_inv x := by
    rcases x with ⟨⟨⟩, s⟩ | ⟨w, hwu, hwv⟩
    · cases s
      · simp
      · simp [huv.symm]
    · simp [hwu, hwv]
  right_inv w := by
    by_cases hwu : w = u
    · simp [hwu]
    · by_cases hwv : w = v
      · simp [hwu, hwv, huv.symm]
      · simp [hwu, hwv]

private lemma card_singleEdgeQuot {W : Type} [Fintype W] [DecidableEq W]
    {u v : W} (huv : u ≠ v) :
    Fintype.card (Unit ⊕ {w : W // w ≠ u ∧ w ≠ v}) = Fintype.card W - 1 := by
  have hW : Fintype.card W = 2 + Fintype.card {w : W // w ≠ u ∧ w ≠ v} := by
    rw [← Fintype.card_congr (singleEdgeEquiv huv)]
    simp [Fintype.card_sum, Fintype.card_prod]
  have hQ : Fintype.card (Unit ⊕ {w : W // w ≠ u ∧ w ≠ v}) =
      1 + Fintype.card {w : W // w ≠ u ∧ w ≠ v} := by
    simp [Fintype.card_sum]
  omega

private lemma partialImbalance_singleEdge {W : Type} [Fintype W] [DecidableEq W]
    (x : W → W → ℝ) {u v : W} (huv : u ≠ v) :
    partialImbalance (fun p q => x (singleEdgeEquiv huv p) (singleEdgeEquiv huv q)) () =
      (1 / 2 : ℝ) * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w| := by
  unfold partialImbalance
  have hA : (univ.erase () : Finset Unit) = ∅ := by
    ext a
    cases a
    simp
  rw [hA, sum_empty, zero_add]
  have hsub :
      (∑ b : {w : W // w ≠ u ∧ w ≠ v}, |x u b.1 - x v b.1| / 2) =
        ∑ w ∈ (univ.erase u).erase v, |x u w - x v w| / 2 := by
    rw [← Finset.sum_subtype ((univ.erase u).erase v) (fun w => by simp [and_comm])
      (fun w => |x u w - x v w| / 2)]
  change (∑ b : {w : W // w ≠ u ∧ w ≠ v}, |x u b.1 - x v b.1| / 2) = _
  rw [hsub, ← Finset.sum_div]
  ring

private lemma four_thirds_of_equiv {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂)
    (h : ∀ (z : V₂ → V₂ → ℝ), SubtourFeasible z →
      ∀ (d : V₂ → V₂ → ℝ),
        (∀ a b, d a b = d b a) → (∀ a, d a a = 0) → (∀ a b w, d a w ≤ d a b + d b w) →
        ∃ r : V₂, ∃ l : List V₂, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z) :
    ∀ (z : V₁ → V₁ → ℝ), SubtourFeasible z →
      ∀ (d : V₁ → V₁ → ℝ),
        (∀ a b, d a b = d b a) → (∀ a, d a a = 0) → (∀ a b w, d a w ≤ d a b + d b w) →
        ∃ r : V₁, ∃ l : List V₁, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z := by
  intro z hz d hdsym hdzero hdtri
  let z' : V₂ → V₂ → ℝ := fun a b => z (e.symm a) (e.symm b)
  let d' : V₂ → V₂ → ℝ := fun a b => d (e.symm a) (e.symm b)
  have hz' : SubtourFeasible z' := HalfCuts.subtourFeasible_relabel e.symm hz
  obtain ⟨r, l, hr, hcost⟩ := h z' hz' d'
    (fun a b => hdsym (e.symm a) (e.symm b))
    (fun a => hdzero (e.symm a))
    (fun a b w => hdtri (e.symm a) (e.symm b) (e.symm w))
  obtain ⟨l', hl', hpath⟩ := HalfCuts.tour_relabel e d' r (pathCost d' r l r) ⟨l, hr, rfl⟩
  have hd_eq : (fun a b => d' (e a) (e b)) = d := by
    funext a b
    simp [d']
  have hobj : objective d' z' = objective d z := HalfCuts.objective_relabel e.symm d z
  rw [hd_eq] at hpath
  exact ⟨e.symm r, l', hl', by linarith⟩

/-- With the four-thirds assumption for smaller instances, one marked edge `{u, v}`
gives a tour at each root with an explicit cost bound. -/
theorem exists_single_edge_tour_credit {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card W)
    (hV : Fintype.card V = Fintype.card W - 1)
    (hsmall : ∀ (z : V → V → ℝ), SubtourFeasible z →
      ∀ (d : V → V → ℝ),
        (∀ a b, d a b = d b a) → (∀ a, d a a = 0) → (∀ a b w, d a w ≤ d a b + d b w) →
        ∃ r : V, ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : W → W → ℝ}
    (hcsym : ∀ a b, c a b = c b a)
    (hzero : ∀ a, c a a = 0)
    (hctri : ∀ a b w, c a w ≤ c a b + c b w)
    (hx : SubtourFeasible x)
    {u v : W} (huv : u ≠ v) (root : W) :
    ∃ l : List W, IsTour root l ∧
      pathCost c root l root ≤
        (4 / 3 : ℝ) * objective c x -
          (1 / 3 : ℝ) *
            (4 * x u v - 3 - 2 * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w|) * c u v := by
  let B := {w : W // w ≠ u ∧ w ≠ v}
  let e : (Unit × Bool) ⊕ B ≃ W := singleEdgeEquiv huv
  have hcardQ : Fintype.card (Unit ⊕ B) = Fintype.card W - 1 := card_singleEdgeQuot huv
  have hBpos : 0 < Fintype.card B := by
    have hsum : Fintype.card (Unit ⊕ B) = 1 + Fintype.card B := by simp [Fintype.card_sum]
    omega
  haveI : Nonempty B := Fintype.card_pos_iff.mp hBpos
  obtain ⟨b₀⟩ := ‹Nonempty B›
  haveI : Nontrivial (Unit ⊕ B) := ⟨⟨Sum.inl (), Sum.inr b₀, by simp⟩⟩
  have hsmallQ := four_thirds_of_equiv (Fintype.equivOfCardEq (hcardQ.trans hV.symm)) hsmall
  let c' : ((Unit × Bool) ⊕ B) → ((Unit × Bool) ⊕ B) → ℝ := fun p q => c (e p) (e q)
  let x' : ((Unit × Bool) ⊕ B) → ((Unit × Bool) ⊕ B) → ℝ := fun p q => x (e p) (e q)
  have hx' : SubtourFeasible x' := HalfCuts.subtourFeasible_relabel e hx
  obtain ⟨l', hl', hcost'⟩ := exists_partial_tour_credit hsmallQ
    (fun p q => hcsym (e p) (e q))
    (fun p => hzero (e p))
    (fun p q r => hctri (e p) (e q) (e r))
    hx' (e.symm root)
  have hlW : IsTour root (l'.map e) := by
    simpa [Equiv.apply_symm_apply] using SelectedCutTours.isTour_map_equiv e.symm hl'
  have hpath : pathCost c root (l'.map e) root = pathCost c' (e.symm root) l' (e.symm root) := by
    simpa [c', Equiv.apply_symm_apply] using
      DirectedProjection.pathCost_map e c (e.symm root) l' (e.symm root)
  have hobj : objective c' x' = objective c x := HalfCuts.objective_relabel e c x
  have himb : partialImbalance x' () =
      (1 / 2 : ℝ) * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w| :=
    partialImbalance_singleEdge x huv
  simp only [Fintype.sum_unique] at hcost'
  rw [himb, hobj] at hcost'
  change pathCost c' (e.symm root) l' (e.symm root) ≤
      (4 / 3 : ℝ) * objective c x -
        (1 / 3 : ℝ) *
          ((4 * x u v - 3 -
            4 * ((1 / 2 : ℝ) * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w|)) *
            c u v) at hcost'
  refine ⟨l'.map e, hlW, ?_⟩
  rw [hpath]
  linarith

/-- A test on one edge reduces the four-thirds bound to the smaller size. -/
theorem exists_single_edge_tour_four_thirds {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card W)
    (hV : Fintype.card V = Fintype.card W - 1)
    (hsmall : ∀ (z : V → V → ℝ), SubtourFeasible z →
      ∀ (d : V → V → ℝ),
        (∀ a b, d a b = d b a) → (∀ a, d a a = 0) → (∀ a b w, d a w ≤ d a b + d b w) →
        ∃ r : V, ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : W → W → ℝ}
    (hcsym : ∀ a b, c a b = c b a)
    (hzero : ∀ a, c a a = 0)
    (hctri : ∀ a b w, c a w ≤ c a b + c b w)
    (hx : SubtourFeasible x)
    {u v : W} (huv : u ≠ v)
    (hbound : (3 / 4 : ℝ) + (1 / 2 : ℝ) * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w| ≤ x u v)
    (root : W) :
    ∃ l : List W, IsTour root l ∧
      pathCost c root l root ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨l, hl, hcost⟩ :=
    exists_single_edge_tour_credit hcard hV hsmall hcsym hzero hctri hx huv root
  have hnn : 0 ≤ c u v := by linarith [hctri u v u, hzero u, hcsym v u]
  have hcred : 0 ≤ (4 * x u v - 3 - 2 * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w|) * c u v :=
    mul_nonneg (by linarith) hnn
  exact ⟨l, hl, by linarith⟩

/-- In a smallest counterexample each edge has positive cost and satisfies a strict weight bound. -/
theorem single_edge_obstruction_of_counterexample {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card W)
    (hV : Fintype.card V = Fintype.card W - 1)
    (hsmall : ∀ (z : V → V → ℝ), SubtourFeasible z →
      ∀ (d : V → V → ℝ),
        (∀ a b, d a b = d b a) → (∀ a, d a a = 0) → (∀ a b w, d a w ≤ d a b + d b w) →
        ∃ r : V, ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : W → W → ℝ}
    (hcsym : ∀ a b, c a b = c b a)
    (hzero : ∀ a, c a a = 0)
    (hctri : ∀ a b w, c a w ≤ c a b + c b w)
    (hx : SubtourFeasible x)
    (root : W)
    (hce : ∀ l : List W, IsTour root l →
      (4 / 3 : ℝ) * objective c x < pathCost c root l root)
    {u v : W} (huv : u ≠ v) :
    0 < c u v ∧
      x u v < (3 / 4 : ℝ) + (1 / 2 : ℝ) * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w| := by
  obtain ⟨l, hl, hcost⟩ :=
    exists_single_edge_tour_credit hcard hV hsmall hcsym hzero hctri hx huv root
  have hlt := hce l hl
  have hneg :
      (4 * x u v - 3 - 2 * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w|) * c u v < 0 := by
    linarith
  have hnn : 0 ≤ c u v := by linarith [hctri u v u, hzero u, hcsym v u]
  rcases eq_or_lt_of_le hnn with hc0 | hcpos
  · rw [← hc0, mul_zero] at hneg
    linarith
  · refine ⟨hcpos, ?_⟩
    by_contra hge
    push_neg at hge
    have hpos :
        0 ≤ (4 * x u v - 3 - 2 * ∑ w ∈ (univ.erase u).erase v, |x u w - x v w|) * c u v :=
      mul_nonneg (by linarith) hnn
    linarith

end SingleEdge

#print axioms imbalance_padPoint_inl_eq_partialImbalance
#print axioms exists_partial_contracted_tour_credit
#print axioms exists_partial_tour_credit
#print axioms exists_partial_tour_four_thirds_of_credit
#print axioms exists_partial_tour_four_thirds_of_pointwise
#print axioms exists_violating_partial_pair_of_counterexample
#print axioms exists_single_edge_tour_credit
#print axioms exists_single_edge_tour_four_thirds
#print axioms single_edge_obstruction_of_counterexample

end PairMeanCost
