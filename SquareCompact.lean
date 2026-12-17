import SquareFaces
import Mathlib.Analysis.Convex.Topology

/-!
The finite moment projection of each square system is compact.
Thus, each strict objective bound has one positive margin.
-/

namespace Localizing

open Finset

variable {E : Type*} [DecidableEq E]

private theorem PSD.nonneg_le_empty {k : ℕ} {m : Finset E → ℝ}
    (h : PSD k m) {S : Finset E} (hS : S.card ≤ k) :
    0 ≤ m S ∧ m S ≤ m ∅ := by
  constructor
  · exact psd_nonneg h hS
  · have hquad := h Bool (fun b => if b then S else ∅)
        (fun b => if b then (-1 : ℝ) else 1) (by intro b; cases b <;> simp [hS])
    simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,empty_union,union_empty,
      union_idempotent] at hquad
    linarith

/-- A positive semidefinite moment is at most the empty moment in absolute value. -/
theorem PSD.abs_le_empty {k : ℕ} {m : Finset E → ℝ} (h : PSD k m)
    {S : Finset E} (hcard : S.card ≤ 2 * k) : |m S| ≤ m ∅ := by
  obtain ⟨A,hAS,hAcard⟩ := exists_subset_card_eq
    (show min k S.card ≤ S.card from min_le_right _ _)
  let B := S \ A
  have hBcard : B.card ≤ k := by
    rw [show B.card = S.card - A.card by exact card_sdiff hAS,hAcard]
    omega
  have hAcard' : A.card ≤ k := by rw [hAcard]; exact min_le_left _ _
  have hAB : A ∪ B = S := union_sdiff_of_subset hAS
  obtain ⟨hA0,hA1⟩ := h.nonneg_le_empty hAcard'
  obtain ⟨hB0,hB1⟩ := h.nonneg_le_empty hBcard
  have hplus := h Bool (fun b => if b then A else B) (fun _ => (1 : ℝ))
    (by intro b; cases b <;> simp [hAcard',hBcard])
  have hminus := h Bool (fun b => if b then A else B)
    (fun b => if b then (-1 : ℝ) else 1)
    (by intro b; cases b <;> simp [hAcard',hBcard])
  simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,union_idempotent,
    union_comm B A,hAB] at hplus hminus
  rw [abs_le]
  constructor <;> linarith

end Localizing

namespace SubtourSquares

open Finset FractionalCuts LiteralLifting Localizing LiftedSubtour TourHull

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remove the moments above a specified degree. -/
def truncate (D : ℕ) (m : Finset (V × V) → ℝ) (U : Finset (V × V)) : ℝ :=
  if U.card ≤ D then m U else 0

omit [Fintype V] [DecidableEq V] in
private theorem truncate_eq {D : ℕ} {m : Finset (V × V) → ℝ}
    {U : Finset (V × V)} (hU : U.card ≤ D) : truncate D m U = m U := by
  simp [truncate,hU]

/-- Each square system has a witness in the unit moment box. -/
theorem truncate_subtourSOS {d : ℕ} {m : Finset (V × V) → ℝ}
    (h : SubtourSOS d m) : SubtourSOS d (truncate (2 * (d + 1)) m) where
  norm := by simp [truncate,h.norm]
  psd := by
    intro T _ S y hS
    have hcard (i j : T) : (S i ∪ S j).card ≤ 2 * (d + 1) :=
      (card_union_le _ _).trans (by have hi := hS i; have hj := hS j; omega)
    convert h.psd T S y hS using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [truncate_eq]
    exact hcard i j
  subtour_psd f hf := by
    intro T _ S y hS
    have hcard (i j : T) : (S i ∪ S j).card ≤ 2 * d :=
      (card_union_le _ _).trans (by have hi := hS i; have hj := hS j; omega)
    have hres (U : Finset (V × V)) (hU : U.card ≤ 2 * d) :
        subtourResidual (truncate (2 * (d + 1)) m) f U = subtourResidual m f U := by
      unfold subtourResidual linearResidual
      rw [truncate_eq (by omega)]
      refine congrArg (fun z => -2 * m U + z) ?_
      refine sum_congr rfl fun e _ => ?_
      rw [truncate_eq]
      exact (card_insert_le e U).trans (by omega)
    convert h.subtour_psd f hf T S y hS using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hres]
    exact hcard i j
  symm U hU i j := by
    rw [truncate_eq,truncate_eq,h.symm U hU i j]
    · exact (card_insert_le _ _).trans (by omega)
    · exact (card_insert_le _ _).trans (by omega)
  diag U hU i := by
    rw [truncate_eq,h.diag U hU i]
    exact (card_insert_le _ _).trans (by omega)
  row_sum U hU i := by
    rw [truncate_eq]
    · calc
        ∑ j : V, truncate (2 * (d + 1)) m (insert (i,j) U)
            = ∑ j : V, m (insert (i,j) U) := by
                refine sum_congr rfl fun j _ => truncate_eq ?_
                exact (card_insert_le _ _).trans (by omega)
        _ = 2 * m U := h.row_sum U hU i
    · omega

private theorem isClosed_forall {X ι : Type*} [TopologicalSpace X]
    (p : X → ι → Prop) (hp : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter hp

private theorem isClosed_psd_preimage {X E : Type*} [TopologicalSpace X] [DecidableEq E]
    (k : ℕ) (M : X → Finset E → ℝ) (hM : ∀ U, Continuous fun x => M x U) :
    IsClosed {x | PSD k (M x)} := by
  rw [show {x | PSD k (M x)} =
      ⋂ (n : ℕ) (S : Fin n → Finset E) (y : Fin n → ℝ),
        {x | (∀ i, (S i).card ≤ k) →
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, y i * y j * M x (S i ∪ S j)} by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    exact psd_iff_fin k (M x)]
  refine isClosed_iInter fun n => isClosed_iInter fun S => isClosed_iInter fun y => ?_
  by_cases hS : ∀ i, (S i).card ≤ k
  · simp only [hS,forall_const,true_implies]
    apply isClosed_le continuous_const
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact continuous_const.mul (hM (S i ∪ S j))
  · simp [hS]

/-- The full square constraint set is closed. -/
theorem isClosed_subtourSOS (d : ℕ) :
    IsClosed {m : Finset (V × V) → ℝ | SubtourSOS d m} := by
  let normSet := {m : Finset (V × V) → ℝ | m ∅ = 1}
  let psdSet := {m : Finset (V × V) → ℝ | PSD (d + 1) m}
  let cutSet := {m : Finset (V × V) → ℝ |
    ∀ f : V → Bool, (∃ a b : V, f a ≠ f b) → PSD d (subtourResidual m f)}
  let symmSet := {m : Finset (V × V) → ℝ |
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i j : V, m (insert (i,j) U) = m (insert (j,i) U)}
  let diagSet := {m : Finset (V × V) → ℝ |
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i : V, m (insert (i,i) U) = 0}
  let rowSet := {m : Finset (V × V) → ℝ |
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i : V, ∑ j : V, m (insert (i,j) U) = 2 * m U}
  have hnorm : IsClosed normSet := isClosed_eq (continuous_apply ∅) continuous_const
  have hpsd : IsClosed psdSet := isClosed_psd_preimage (d + 1) (fun m => m) fun U =>
    continuous_apply U
  have hcut : IsClosed cutSet := by
    apply isClosed_forall
    intro f
    by_cases hf : ∃ a b : V, f a ≠ f b
    · simp only [hf,true_implies]
      apply isClosed_psd_preimage d (fun m => subtourResidual m f)
      intro U
      unfold subtourResidual linearResidual
      fun_prop
    · simp [hf]
  have hsymm : IsClosed symmSet := by
    apply isClosed_forall
    intro U
    by_cases hU : U.card ≤ 2 * d
    · simp only [hU,true_implies]
      apply isClosed_forall
      intro i
      apply isClosed_forall
      intro j
      exact isClosed_eq (continuous_apply _) (continuous_apply _)
    · simp [hU]
  have hdiag : IsClosed diagSet := by
    apply isClosed_forall
    intro U
    by_cases hU : U.card ≤ 2 * d
    · simp only [hU,true_implies]
      apply isClosed_forall
      intro i
      exact isClosed_eq (continuous_apply _) continuous_const
    · simp [hU]
  have hrow : IsClosed rowSet := by
    apply isClosed_forall
    intro U
    by_cases hU : U.card ≤ 2 * d
    · simp only [hU,true_implies]
      apply isClosed_forall
      intro i
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp [hU]
  have hEq : {m : Finset (V × V) → ℝ | SubtourSOS d m} =
      normSet ∩ psdSet ∩ cutSet ∩ symmSet ∩ diagSet ∩ rowSet := by
    ext m
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,normSet,psdSet,cutSet,symmSet,
      diagSet,rowSet]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.norm,h.psd⟩,h.subtour_psd⟩,h.symm⟩,h.diag⟩,h.row_sum⟩
    · rintro ⟨⟨⟨⟨⟨hn,hp⟩,hc⟩,hs⟩,hd⟩,hr⟩
      exact ⟨hn,hp,hc,hs,hd,hr⟩
  rw [hEq]
  exact ((((hnorm.inter hpsd).inter hcut).inter hsymm).inter hdiag).inter hrow

private def boundedWitnesses (d : ℕ) : Set (Finset (V × V) → ℝ) :=
  {m | SubtourSOS d m ∧ ∀ U, |m U| ≤ 1}

private theorem isCompact_boundedWitnesses (d : ℕ) :
    IsCompact (boundedWitnesses (V := V) d) := by
  have hboxClosed : IsClosed {m : Finset (V × V) → ℝ | ∀ U, |m U| ≤ 1} := by
    apply isClosed_forall
    intro U
    exact isClosed_le (continuous_abs.comp (continuous_apply U)) continuous_const
  have hclosed : IsClosed (boundedWitnesses (V := V) d) :=
    (isClosed_subtourSOS d).inter hboxClosed
  have hpibox : Bornology.IsBounded
      (Set.univ.pi fun _ : Finset (V × V) => Set.Icc (-1 : ℝ) 1) :=
    Bornology.IsBounded.pi fun _ => isCompact_Icc.isBounded
  have hbounded : Bornology.IsBounded (boundedWitnesses (V := V) d) := by
    refine hpibox.subset ?_
    intro m hm
    rw [Set.mem_pi]
    intro U _
    exact abs_le.mp (hm.2 U)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hbounded⟩

private theorem truncate_mem_boundedWitnesses {d : ℕ}
    {m : Finset (V × V) → ℝ} (h : SubtourSOS d m) :
    truncate (2 * (d + 1)) m ∈ boundedWitnesses (V := V) d := by
  constructor
  · exact truncate_subtourSOS h
  · intro U
    by_cases hU : U.card ≤ 2 * (d + 1)
    · rw [truncate_eq hU]
      simpa [h.norm] using h.psd.abs_le_empty hU
    · simp [truncate,hU]

/-- The first-moment projection of each square system is compact. -/
theorem isCompact_projection (d : ℕ) : IsCompact (projection (V := V) d ∅) := by
  let first : (Finset (V × V) → ℝ) → V → V → ℝ := fun m i j => m {(i,j)}
  have hfirst : Continuous first := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_apply {(i,j)}
  have hEq : projection (V := V) d ∅ = first '' boundedWitnesses (V := V) d := by
    ext x
    constructor
    · rintro ⟨_,m,hm,rfl⟩
      let mt := truncate (2 * (d + 1)) m
      refine ⟨mt,truncate_mem_boundedWitnesses hm,?_⟩
      funext i j
      dsimp only [first,mt]
      rw [truncate_eq]
      · simp only [card_singleton]
        omega
    · rintro ⟨m,hm,rfl⟩
      exact ⟨by simp [Tight],m,hm.1,rfl⟩
  rw [hEq]
  exact (isCompact_boundedWitnesses d).image hfirst

/-- Each strict objective bound on the projection has one positive margin. -/
theorem exists_uniform_margin {d : ℕ} (c : V → V → ℝ) (v : ℝ)
    (hne : (projection (V := V) d ∅).Nonempty)
    (hstrict : ∀ x ∈ projection (V := V) d ∅, v < objective c x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ projection (V := V) d ∅, v + ε ≤ objective c x := by
  have hcont : Continuous (objective c) := by
    unfold objective
    fun_prop
  obtain ⟨x,hx,hmin⟩ := (isCompact_projection (V := V) d).exists_isMinOn hne hcont.continuousOn
  let ε := objective c x - v
  refine ⟨ε,sub_pos.mpr (hstrict x hx),?_⟩
  intro y hy
  have hxy := hmin hy
  change objective c x ≤ objective c y at hxy
  dsimp only [ε]
  linarith

#print axioms truncate_subtourSOS
#print axioms Localizing.PSD.abs_le_empty
#print axioms isCompact_projection
#print axioms exists_uniform_margin

end SubtourSquares
