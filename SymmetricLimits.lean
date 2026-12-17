import SymmetricFamily
import SAEquivalence

/-!
# Symmetric Hierarchy Limits

The natural-number constant below represents a positive level density by its reciprocal.
-/

namespace SymmetricLimits

open Finset TSPRealTours
open DirectedGap

noncomputable section

/-- A strict gap exists for a normalized positive symmetric metric. -/
def HasStrictGap (ρ : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (_ : Nontrivial V)
    (c x : V → V → ℝ),
    (∀ u, c u u = 0) ∧
    (∀ u v, u ≠ v → 1 ≤ c u v) ∧
    (∀ u v, c u v = c v u) ∧
    (∀ u v w, c u w ≤ c u v + c v w) ∧
    FractionalCuts.SubtourFeasible x ∧
    0 < FractionalCuts.objective c x ∧
    ∀ a l, IsTour a l → ρ * FractionalCuts.objective c x < pathCost c a l a

/-- The two hierarchies have the same first moments at the stated levels. -/
def SharedFamily (ρ : ℝ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
    ∃ (W : Type) (_ : Fintype W) (_ : LinearOrder W) (b : W → W → ℝ),
      N ≤ Fintype.card W ∧ Nontrivial W ∧
      (∀ u, b u u = 0) ∧
      (∀ u v, u ≠ v → 1 ≤ b u v) ∧
      (∀ u v, b u v = b v u) ∧
      (∀ u v w, b u w ≤ b u v + b v w) ∧
      ∀ t r : ℕ, 2 ≤ r → K * t ≤ Fintype.card W →
        K * r ^ 2 ≤ Fintype.card W →
        ∃ y z,
          StandardSA.Feasible t y ∧ StandardSOS.Feasible r z ∧
          (∀ e, y {e} = z {e}) ∧
          0 < (∑ e : StandardSA.Edge W, b e.val.1 e.val.2 * y {e}) ∧
          ∀ a l, IsTour a l →
            ρ * (∑ e : StandardSA.Edge W, b e.val.1 e.val.2 * y {e}) <
              pathCost b a l a

private theorem subtourFeasible_of_feasible {V : Type} [Fintype V] [LinearOrder V]
    {t : ℕ} {y : Finset (StandardSA.Edge V) → ℝ} (h : StandardSA.Feasible t y) :
    FractionalCuts.SubtourFeasible (StandardSA.projection y) := by
  have hs := (SAEquivalence.feasible_iff_signed_orderedMoment h.truncated).mp h
  rw [← SAEquivalence.ofOrdered_orderedMoment h,funext fun i =>
    funext fun j => StandardSA.projection_ofOrdered hs i j]
  exact hs.projection

private theorem outgoing_cut_of_subtourFeasible {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (h : FractionalCuts.SubtourFeasible x)
    (f : V → Bool) (hf : ∃ a b, f a ≠ f b) :
    1 ≤ ∑ u, ∑ v, if f u = true ∧ f v = false then x u v / 2 else 0 := by
  let U := univ.filter (fun u ↦ f u = true)
  have hU : U.Nonempty := by
    obtain ⟨a, b, hab⟩ := hf
    cases ha : f a <;> cases hb : f b
    · simp_all
    · exact ⟨b, by simp [U, hb]⟩
    · exact ⟨a, by simp [U, ha]⟩
    · simp_all
  have hproper : U ≠ univ := by
    obtain ⟨a, b, hab⟩ := hf
    cases ha : f a <;> cases hb : f b
    · simp_all
    · intro hEq
      have : a ∈ U := by rw [hEq]; simp
      simp [U, ha] at this
    · intro hEq
      have : b ∈ U := by rw [hEq]; simp
      simp [U, hb] at this
    · simp_all
  have hs := h.subtour U hU hproper
  have heq : (∑ u, ∑ v,
      if f u = true ∧ f v = false then x u v else 0) =
      FractionalCuts.cutWeight x U := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    calc
      (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) =
          ∑ u, if f u = true then ∑ v, if f v = false then x u v else 0 else 0 := by
            apply sum_congr rfl
            intro u _
            by_cases hu : f u = true <;> simp [hu]
      _ = ∑ u ∈ U, ∑ v ∈ Uᶜ, x u v := by
        rw [sum_filter]
        apply sum_congr rfl
        intro u _
        by_cases hu : f u = true
        · have hinner : univ.filter (fun v ↦ f v = false) = Uᶜ := by
            ext v
            simp [U]
          simp only [hu, if_true]
          rw [← sum_filter, hinner]
        · rw [if_neg hu]
          simp [U, hu]
  have hscale : (∑ u, ∑ v,
      if f u = true ∧ f v = false then x u v / 2 else 0) =
      (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) / 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro u _
    rw [sum_div]
    apply sum_congr rfl
    intro v _
    split <;> simp_all
  rw [hscale, heq]
  linarith

private theorem directed_of_subtourFeasible {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (h : FractionalCuts.SubtourFeasible x) :
    ATbal 1 (fun u v ↦ x u v / 2) := by
  have hle (u v : V) : x u v ≤ 2 := by
    calc
      x u v ≤ ∑ w, x u w :=
        single_le_sum (fun w _ ↦ h.nonneg u w) (mem_univ v)
      _ = 2 := h.row_sum u
  constructor
  · norm_num
  · intro u v
    constructor <;> linarith [h.nonneg u v, hle u v]
  · intro u
    simp [h.diag_zero]
  · exact fun u => sum_congr rfl fun v _ => congrArg (· / 2) (h.symm u v)
  · exact outgoing_cut_of_subtourFeasible h
  · intro f hf
    have hn := outgoing_cut_of_subtourFeasible h (fun u ↦ !f u) (by
      obtain ⟨a, b, hab⟩ := hf
      exact ⟨a, b, fun heq ↦ hab (by simpa using congrArg Bool.not heq)⟩)
    have heq : (∑ u, ∑ v,
        if (fun w ↦ !f w) u = true ∧ (fun w ↦ !f w) v = false
        then x u v / 2 else 0) =
        ∑ u, ∑ v, if f u = false ∧ f v = true then x u v / 2 else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      cases hu : f u <;> cases hv : f v <;> simp [hu, hv]
    rw [← heq]
    exact hn

private theorem objective_half {V : Type} [Fintype V]
    (c x : V → V → ℝ) :
    (∑ u, ∑ v, c u v * (x u v / 2)) = FractionalCuts.objective c x := by
  unfold FractionalCuts.objective
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  ring

/-- A strict symmetric Held–Karp gap is equivalent to one shared hierarchy family. -/
theorem strict_gap_iff_shared {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasStrictGap ρ ↔ SharedFamily ρ := by
  constructor
  · rintro ⟨V, iV, oV, nV, c, x, h0, h1, hsym, htri, hx, hobj, hgap⟩
    letI : Fintype V := iV
    letI : LinearOrder V := oV
    letI : Nontrivial V := nV
    let d : V → V → ℝ := fun u v ↦ x u v / 2
    have hd : ATbal 1 d := directed_of_subtourFeasible hx
    have hgap' : ∀ a l, IsTour a l →
        ρ * (∑ u, ∑ v, c u v * d u v) < pathCost c a l a := by
      intro a l htour
      rw [objective_half]
      exact hgap a l htour
    exact SymmetricFamily.exists_family hρ c h0 h1 hsym htri d hd hgap'
  · rintro ⟨K, hK, hfamily⟩
    obtain ⟨W, iW, oW, b, hcard, nW, h0, h1, hsym, htri, horders⟩ :=
      hfamily (4 * K)
    letI : Fintype W := iW
    letI : LinearOrder W := oW
    letI : Nontrivial W := nW
    obtain ⟨y, z, hy, _hz, _hshare, hobj, hgap⟩ := horders 0 2 (by omega) (by omega) (by
      norm_num at hcard ⊢
      omega)
    have hx : FractionalCuts.SubtourFeasible (StandardSA.projection y) :=
      subtourFeasible_of_feasible hy
    have hobjective : FractionalCuts.objective b (StandardSA.projection y) =
        ∑ e : StandardSA.Edge W, b e.val.1 e.val.2 * y {e} := by
      simpa [FractionalCuts.objective, StandardSA.objective] using
        PathSystems.unordered_objective b hsym y
    refine ⟨W, inferInstance, inferInstance, inferInstance, b, StandardSA.projection y,
      h0, h1, hsym, htri, hx, ?_, ?_⟩
    · rw [hobjective]
      exact hobj
    · intro a l htour
      rw [hobjective]
      exact hgap a l htour

private theorem objective_cost_id {V : Type} [Fintype V] [DecidableEq V]
    (c x : V → V → ℝ) (A : ℝ) (hx : FractionalCuts.SubtourFeasible x) :
    FractionalCuts.objective (DirectedProjection.cost id c A) x =
      A * FractionalCuts.objective c x + Fintype.card V := by
  have hones : (∑ u, ∑ v, (if u = v then 0 else 1 : ℝ) * x u v) =
      2 * Fintype.card V := by
    calc
      (∑ u, ∑ v, (if u = v then 0 else 1 : ℝ) * x u v) =
          ∑ u, ∑ v, x u v := by
            apply sum_congr rfl
            intro u _
            apply sum_congr rfl
            intro v _
            by_cases huv : u = v
            · subst v
              simp [hx.diag_zero]
            · simp [huv]
      _ = ∑ _u : V, (2 : ℝ) := by
        apply sum_congr rfl
        intro u _
        exact hx.row_sum u
      _ = 2 * Fintype.card V := by simp [mul_comm]
  unfold FractionalCuts.objective DirectedProjection.cost
  simp_rw [add_mul, sum_add_distrib]
  rw [hones]
  simp only [id_eq]
  have hfactor : (∑ u, ∑ v, A * c u v * x u v) =
      A * ∑ u, ∑ v, c u v * x u v := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [hfactor]
  ring

private theorem positive_gap_of_counterexample {V : Type} [Fintype V] [LinearOrder V]
    [Nontrivial V] (c x : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (hnonneg : ∀ u v, 0 ≤ c u v)
    (hsymm : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : FractionalCuts.SubtourFeasible x)
    (hcounter : ∀ a l, IsTour a l →
      (4 / 3 : ℝ) * FractionalCuts.objective c x < pathCost c a l a) :
    HasStrictGap (4 / 3 : ℝ) := by
  obtain ⟨a, l, htour, hmin⟩ := DirectedGap.tour_minimum c
  let s := pathCost c a l a - (4 / 3 : ℝ) * FractionalCuts.objective c x
  have hs : 0 < s := by
    dsimp [s]
    linarith [hcounter a l htour]
  let A : ℝ := (Fintype.card V + 1) / s
  have hncard : (0 : ℝ) < Fintype.card V := by positivity
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (by linarith) hs
  let c' : V → V → ℝ := DirectedProjection.cost id c A
  have hc0 : ∀ u, c' u u = 0 := by
    intro u
    simp [c', DirectedProjection.cost, h0]
  have hc1 : ∀ u v, u ≠ v → 1 ≤ c' u v := by
    intro u v huv
    simp only [c', DirectedProjection.cost, id_eq, if_neg huv]
    nlinarith [mul_nonneg hA.le (hnonneg u v)]
  have hcsymm : ∀ u v, c' u v = c' v u := by
    intro u v
    simp [c', DirectedProjection.cost, hsymm, eq_comm]
  have hctri := DirectedProjection.cost_triangle (id : V → V) c hA htri
  have hobj : FractionalCuts.objective c' x =
      A * FractionalCuts.objective c x + Fintype.card V := by
    exact objective_cost_id c x A hx
  have hobj_nonneg : 0 ≤ FractionalCuts.objective c x := by
    unfold FractionalCuts.objective
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    exact mul_nonneg (hnonneg u v) (hx.nonneg u v)
  have hobj_pos : 0 < FractionalCuts.objective c' x := by
    rw [hobj]
    nlinarith [mul_nonneg hA.le hobj_nonneg]
  have hAs : A * s = Fintype.card V + 1 := by
    dsimp [A]
    field_simp
  have hgap : ∀ b q, IsTour b q →
      (4 / 3 : ℝ) * FractionalCuts.objective c' x < pathCost c' b q b := by
    intro b q hq
    have hcost := DirectedProjection.cost_formula (p := id) c A hq
    simp only [id_eq] at hcost
    rw [hcost, hobj]
    have hminimum := hmin b q hq
    dsimp [s] at hAs
    nlinarith
  exact ⟨V, inferInstance, inferInstance, inferInstance, c', x,
    hc0, hc1, hcsymm, hctri, hx, hobj_pos, hgap⟩

/-- The global four-thirds Held–Karp bound for symmetric metrics. -/
def FourThirdsBound : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (_ : Nontrivial V)
    (c x : V → V → ℝ),
    (∀ u, c u u = 0) →
    (∀ u v, 0 ≤ c u v) →
    (∀ u v, c u v = c v u) →
    (∀ u v w, c u w ≤ c u v + c v w) →
    FractionalCuts.SubtourFeasible x →
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x

/-- The global four-thirds bound excludes a shared family with a strict four-thirds gap. -/
theorem four_thirds_excludes_shared (hupper : FourThirdsBound) :
    ¬SharedFamily (4 / 3 : ℝ) := by
  intro hfamily
  have hgap := (strict_gap_iff_shared (by norm_num : (0 : ℝ) ≤ 4 / 3)).2 hfamily
  obtain ⟨V, iV, oV, nV, c, x, h0, h1, hsym, htri, hx, _hobj, hlower⟩ := hgap
  letI : Fintype V := iV
  letI : LinearOrder V := oV
  letI : Nontrivial V := nV
  have hnonneg : ∀ u v, 0 ≤ c u v := by
    intro u v
    by_cases huv : u = v
    · subst v
      rw [h0]
    · exact le_trans (by norm_num) (h1 u v huv)
  obtain ⟨a, l, htour, hcost⟩ :=
    hupper V inferInstance inferInstance inferInstance c x h0 hnonneg hsym htri hx
  exact (not_le_of_gt (hlower a l htour)) hcost

/-- The four-thirds conjecture is equivalent to the absence of these joint strict gaps. -/
theorem four_thirds_iff_no_shared :
    FourThirdsBound ↔ ¬SharedFamily (4 / 3 : ℝ) := by
  constructor
  · exact four_thirds_excludes_shared
  · intro hn V iV oV nV c x h0 hnonneg hsym htri hx
    letI : Fintype V := iV
    letI : LinearOrder V := oV
    letI : Nontrivial V := nV
    by_contra hnone
    have hcounter : ∀ a l, IsTour a l →
        (4 / 3 : ℝ) * FractionalCuts.objective c x < pathCost c a l a := by
      intro a l htour
      exact lt_of_not_ge (fun hle ↦ hnone ⟨a, l, htour, hle⟩)
    have hgap := positive_gap_of_counterexample c x h0 hnonneg hsym htri hx hcounter
    exact hn ((strict_gap_iff_shared (by norm_num)).1 hgap)

#print axioms strict_gap_iff_shared
#print axioms four_thirds_iff_no_shared

end

end SymmetricLimits
