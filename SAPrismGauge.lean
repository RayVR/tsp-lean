import SALifting
import PrismRank

/-!
The Sherali–Adams gap stays constant after a gauge shift or a change of vertex labels.
-/

namespace SAPrismGauge

open Finset FractionalCuts LiteralLifting LiftedSubtour StandardSA

noncomputable section

variable {V W I : Type*} [Fintype V] [Fintype W] [LinearOrder V]
  [DecidableEq W] [Fintype I] [LinearOrder I]

/-- Pull an ordered moment sequence through a vertex equivalence. -/
def pullMoment (e : V ≃ W) (m : Finset (W × W) → ℝ)
    (S : Finset (V × V)) : ℝ :=
  m (S.image (e.prodCongr e))

omit [Fintype V] [Fintype W] in
private theorem eval_pullMoment (e : V ≃ W) (m : Finset (W × W) → ℝ)
    (S : Finset (V × V)) (N : List (V × V)) :
    eval (pullMoment e m) S N =
      eval m (S.image (e.prodCongr e)) (N.map (e.prodCongr e)) := by
  induction N generalizing S with
  | nil => rfl
  | cons a N ih => simp [eval,ih,pullMoment,image_insert]

omit [Fintype V] [Fintype W] [LinearOrder V] in
private theorem image_budget (e : V ≃ W) {t : ℕ}
    {S : Finset (V × V)} {N : List (V × V)}
    (h : S.card + N.length ≤ t) :
    (S.image (e.prodCongr e)).card + (N.map (e.prodCongr e)).length ≤ t := by
  rw [card_image_of_injective _ (e.prodCongr e).injective,List.length_map]
  exact h

omit [LinearOrder V] [DecidableEq W] in
/-- A vertex equivalence gives a new feasible point. -/
theorem feasible_comap (e : V ≃ W) {q : ℝ} {x : W → W → ℝ}
    (h : feasible q x) : feasible q (fun u v => x (e u) (e v)) where
  nonneg_q := h.nonneg_q
  nonneg_x := fun u v => h.nonneg_x (e u) (e v)
  le_q := fun u v => h.le_q (e u) (e v)
  symm := fun u v => h.symm (e u) (e v)
  diag := fun u => h.diag (e u)
  row_sum := fun u => by
    rw [e.sum_comp]
    exact h.row_sum (e u)
  subtour := by
    intro f hf
    let g : W → Bool := fun a => f (e.symm a)
    have hg : ∃ a b : W, g a ≠ g b := by
      obtain ⟨a,b,hab⟩ := hf
      exact ⟨e a,e b,by simpa [g]⟩
    have hs := h.subtour g hg
    have hsum :
        (∑ i : V, ∑ j ∈ univ.filter (fun j => f i ≠ f j), x (e i) (e j)) =
          ∑ a : W, ∑ b ∈ univ.filter (fun b => g a ≠ g b), x a b := by
      simp_rw [sum_filter]
      rw [← e.sum_comp]
      apply sum_congr rfl
      intro i _
      rw [← e.sum_comp]
      simp [g]
    rwa [hsum]

/-- New vertex labels give the same signed system. -/
theorem signed_comap (e : V ≃ W) {t : ℕ} {m : Finset (W × W) → ℝ}
    (h : Signed t m) : Signed t (pullMoment e m) where
  normalized := by simp [pullMoment,h.normalized]
  tests S N hbudget := by
    have ht := h.tests (S.image (e.prodCongr e)) (N.map (e.prodCongr e))
      (image_budget e hbudget)
    have hq := eval_pullMoment e m S N
    have hx (u v : V) : eval (pullMoment e m) (insert (u,v) S) N =
        eval m (insert (e u,e v) (S.image (e.prodCongr e)))
          (N.map (e.prodCongr e)) := by
      rw [eval_pullMoment,image_insert]
      rfl
    rw [hq]
    simpa only [hx] using feasible_comap e ht

omit [Fintype V] [Fintype W] [LinearOrder V] in
/-- Relabeling preserves singleton moments. -/
theorem pullMoment_singleton (e : V ≃ W) (m : Finset (W × W) → ℝ) (u v : V) :
    pullMoment e m {(u,v)} = m {(e u,e v)} := by
  simp [pullMoment]

omit [LinearOrder V] [DecidableEq W] in
/-- Relabeling preserves the symmetric matrix objective. -/
theorem objective_comap (e : V ≃ W) (c x : W → W → ℝ) :
    StandardSA.objective (fun u v => c (e u) (e v)) (fun u v => x (e u) (e v)) =
      StandardSA.objective c x := by
  unfold StandardSA.objective
  congr 1
  calc
    _ = ∑ u : V, ∑ b : W, c (e u) b * x (e u) b := by
      apply sum_congr rfl
      intro u _
      exact e.sum_comp (fun b => c (e u) b * x (e u) b)
    _ = _ := e.sum_comp (fun a => ∑ b : W, c a b * x a b)

omit [LinearOrder V] in
/-- A vertex-potential shift adds two times the total potential to each feasible objective. -/
theorem objective_gauge [DecidableEq V] {c d x : V → V → ℝ} (hx : SubtourFeasible x)
    (p : V → ℝ) (hcost : ∀ u v, u ≠ v → c u v = d u v + p u + p v) :
    StandardSA.objective c x = StandardSA.objective d x + 2 * ∑ u, p u := by
  have hreplace : StandardSA.objective c x =
      StandardSA.objective (fun u v => d u v + p u + p v) x := by
    unfold StandardSA.objective
    congr 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases huv : u = v
    · subst v
      simp [hx.diag_zero]
    · rw [hcost u v huv]
  have hleft : (∑ u : V, ∑ v : V, p u * x u v) = 2 * ∑ u, p u := by
    calc
      _ = ∑ u : V, p u * ∑ v : V, x u v := by
        apply sum_congr rfl
        intro u _
        rw [mul_sum]
      _ = _ := by
        simp_rw [hx.row_sum]
        rw [← sum_mul]
        ring
  have hcolumn (v : V) : ∑ u : V, x u v = 2 := by
    calc
      _ = ∑ u : V, x v u := sum_congr rfl fun u _ => hx.symm u v
      _ = 2 := hx.row_sum v
  have hright : (∑ u : V, ∑ v : V, p v * x u v) = 2 * ∑ v, p v := by
    rw [sum_comm]
    calc
      _ = ∑ v : V, p v * ∑ u : V, x u v := by
        apply sum_congr rfl
        intro v _
        rw [mul_sum]
      _ = _ := by
        simp_rw [hcolumn]
        rw [← sum_mul]
        ring
  rw [hreplace]
  unfold StandardSA.objective
  simp only [add_mul,sum_add_distrib]
  rw [hleft,hright]
  ring

/-- The hidden odd prism has the same standard SA gap after a vertex-potential shift. -/
theorem standard_gap {k t : ℕ} (hcard : Fintype.card I = 2*k+1) (ht : t < k)
    (e : V ≃ I × Bool) (p : V → ℝ) (c : V → V → ℝ)
    (hcost : ∀ u v, u ≠ v →
      c u v = CombGap.cost (e u) (e v) + p u + p v) :
    let target := 4 * (Fintype.card I : ℝ) + 2 * ∑ u, p u
    (∀ y : Finset (Edge V) → ℝ, Feasible t y →
      target ≤ StandardSA.objective c (projection y)) ∧
    ∃ y : Finset (Edge V) → ℝ,
      Feasible t y ∧ StandardSA.objective c (projection y) = target := by
  intro target
  let base : V → V → ℝ := fun u v => CombGap.cost (e u) (e v)
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hbase_lower (y : Finset (Edge V) → ℝ) (hy : Feasible t y) :
      4 * (Fintype.card I : ℝ) ≤ StandardSA.objective base (projection y) := by
    have hs := SALifting.to_signed hy
    let xI : I × Bool → I × Bool → ℝ :=
      fun a b => projection y (e.symm a) (e.symm b)
    have hfi : feasible 1 xI := by
      simpa only [xI,SALifting.projection_orderedMoment] using feasible_comap e.symm hs.base
    have hi' : SubtourFeasible xI := hfi.toSubtourFeasible
    have hl := CombGap.lp_lower hi'
    have hl' : 4 * (Fintype.card I : ℝ) ≤ StandardSA.objective CombGap.cost xI := by
      simpa only [StandardSA.objective,FractionalCuts.objective] using hl
    have heq := objective_comap e.symm base (projection y)
    have heq' : StandardSA.objective CombGap.cost xI =
        StandardSA.objective base (projection y) := by
      simpa only [base,xI,Equiv.apply_symm_apply] using heq
    exact hl'.trans_eq heq'
  constructor
  · intro y hy
    have hs := SALifting.to_signed hy
    have hg := objective_gauge hs.projection p hcost
    dsimp only [target]
    rw [← SALifting.objective_orderedMoment y c,hg,
      SALifting.objective_orderedMoment y base]
    exact add_le_add_right (hbase_lower y hy) _
  · have hdegree : 2*t+3 ≤ Fintype.card I := by omega
    obtain ⟨hm,hmobj⟩ := PrismForest.signed_optimum (I := I) hdegree
    let mv : Finset (V × V) → ℝ := pullMoment e (PrismForest.moment (I := I))
    have hmv : Signed t mv := signed_comap e hm
    let y : Finset (Edge V) → ℝ := ofOrdered t mv
    have hy : Feasible t y := of_signed hmv
    refine ⟨y,hy,?_⟩
    have hbase : StandardSA.objective base (projection y) = 4 * (Fintype.card I : ℝ) := by
      rw [objective_ofOrdered hmv]
      have heq := objective_comap e CombGap.cost
        (fun a b => PrismForest.moment (I := I) {(a,b)})
      have hpull : (fun u v => mv {(u,v)}) =
          fun u v => PrismForest.moment (I := I) {(e u,e v)} := by
        funext u v
        exact pullMoment_singleton e (PrismForest.moment (I := I)) u v
      rw [hpull]
      exact heq.trans (by
        simpa only [StandardSA.objective,FractionalCuts.objective] using hmobj)
    have hg := objective_gauge (SALifting.to_signed hy).projection p hcost
    dsimp only [target]
    rw [← SALifting.objective_orderedMoment y c,hg,
      SALifting.objective_orderedMoment y base,hbase]

omit [Fintype V] [Fintype W] [LinearOrder V] [DecidableEq W] in
/-- A change of labels keeps the path cost. -/
theorem pathCost_comap (e : V ≃ W) (c : W → W → ℝ)
    (r : W) (l : List W) (z : W) :
    TSPRealTours.pathCost (fun u v => c (e u) (e v))
      (e.symm r) (l.map e.symm) (e.symm z) = TSPRealTours.pathCost c r l z := by
  induction l generalizing r with
  | nil => simp [TSPRealTours.pathCost]
  | cons a l ih => simp [TSPRealTours.pathCost,ih]

omit [Fintype V] [Fintype W] [LinearOrder V] [DecidableEq W] in
/-- A tour stays a tour after a change of labels. -/
theorem isTour_comap (e : V ≃ W) {r : W} {l : List W}
    (h : TSPRealTours.IsTour r l) :
    TSPRealTours.IsTour (e.symm r) (l.map e.symm) := by
  refine ⟨h.1.map e.symm.injective,?_,?_⟩
  · intro hr
    obtain ⟨a,ha,har⟩ := List.mem_map.mp hr
    have : a = r := e.symm.injective har
    exact h.2.1 (this ▸ ha)
  · intro v
    rcases h.2.2 (e v) with hv | hv
    · left
      simpa using congrArg e.symm hv
    · right
      exact List.mem_map.mpr ⟨e v,hv,by simp⟩

/-- The hidden prism has a tour one unit above the standard SA value. -/
theorem exists_tour_at_gap {k : ℕ} (hcard : Fintype.card I = 2*k+1) (hk : 1 ≤ k)
    (e : V ≃ I × Bool) (p : V → ℝ) (c : V → V → ℝ)
    (hsymm : ∀ u v, c u v = c v u)
    (hcost : ∀ u v, u ≠ v →
      c u v = CombGap.cost (e u) (e v) + p u + p v) :
    ∃ r : V, ∃ l : List V, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r =
        4 * (Fintype.card I : ℝ) + 1 + 2 * ∑ u, p u := by
  have hodd : Odd (Fintype.card I) := ⟨k,by omega⟩
  have hn : 3 ≤ Fintype.card I := by omega
  obtain ⟨r,l,htour,hpath,_⟩ := (PrismRank.levels (I := I) hodd hn 0).2.2.2.2
  let rv : V := e.symm r
  let lv : List V := l.map e.symm
  have htv : TSPRealTours.IsTour rv lv := isTour_comap e htour
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool]
    omega)
  obtain ⟨x,hx,_,hobj⟩ := CutObjectives.tour_point htv
  let base : V → V → ℝ := fun u v => CombGap.cost (e u) (e v)
  have hbaseSymm : ∀ u v, base u v = base v u := fun u v => CombGap.symm (e u) (e v)
  refine ⟨rv,lv,htv,?_⟩
  calc
    TSPRealTours.pathCost c rv lv rv = StandardSA.objective c x := by
      simpa only [StandardSA.objective,FractionalCuts.objective] using (hobj c hsymm).symm
    _ = StandardSA.objective base x + 2 * ∑ u, p u := objective_gauge hx p hcost
    _ = TSPRealTours.pathCost base rv lv rv + 2 * ∑ u, p u := by
      rw [show StandardSA.objective base x = TSPRealTours.pathCost base rv lv rv by
        simpa only [StandardSA.objective,FractionalCuts.objective] using hobj base hbaseSymm]
    _ = 4 * (Fintype.card I : ℝ) + 1 + 2 * ∑ u, p u := by
      rw [show TSPRealTours.pathCost base rv lv rv =
        TSPRealTours.pathCost CombGap.cost r l r from pathCost_comap e CombGap.cost r l r,
        hpath]

#print axioms objective_comap
#print axioms objective_gauge
#print axioms standard_gap
#print axioms pathCost_comap
#print axioms isTour_comap
#print axioms exists_tour_at_gap

#print axioms feasible_comap
#print axioms signed_comap
#print axioms pullMoment_singleton

end

end SAPrismGauge
