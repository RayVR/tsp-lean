import CertifiedSolver
import PrismExchange

namespace PrismLimits
open Finset FractionalCuts LaminarHeights PrismGap PrismPoint SelectedCutTours
open TreeBalance TreeBalance.BinTree TSPRealTours
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Rational cut indicator used by the certified solver. -/
def rationalDelta (P : Finset (V I)) (u v : V I) : ℚ :=
  if decide (u ∈ P) ≠ decide (v ∈ P) then 1 else 0

/-- The laminar tree cost with rational coefficients. -/
def rationalTreeCost (t : BinTree I) (u v : V I) : ℚ :=
  3 * ((∑ P ∈ family t, rationalDelta P u v) +
    ∑ w : V I, (padding (family t) w : ℚ) * rationalDelta {w} u v)

/-- The scaled prism cost with rational coefficients. -/
def rationalCost (t : BinTree I) (ε β : ℚ) (u v : V I) : ℚ :=
  ε * rationalTreeCost t u v +
    (∑ i : I, ∑ j : Fin 3, rationalDelta (column i j) u v) +
    β * (∑ i : I, rationalDelta (abColumns i) u v) +
    ∑ i : I, rationalDelta (blueHandle i) u v

omit [Fintype I] in
@[simp] theorem cast_rationalDelta (P : Finset (V I)) (u v : V I) :
    (rationalDelta P u v : ℝ) = CutObjectives.delta P u v := by
  unfold rationalDelta CutObjectives.delta
  split <;> norm_num

@[simp] theorem cast_rationalTreeCost (t : BinTree I) (u v : V I) :
    (rationalTreeCost t u v : ℝ) = treeCost (family t) u v := by
  simp [rationalTreeCost,treeCost]

@[simp] theorem cast_rationalCost (t : BinTree I) (ε β : ℚ) (u v : V I) :
    (rationalCost t ε β u v : ℝ) = PrismScale.cost t (ε : ℝ) (β : ℝ) u v := by
  simp [rationalCost,PrismScale.cost,bias]

private theorem exists_rational_ratio {B n L T ρ : ℝ}
    (hn : 0 < n) (hgap : ρ * L < T) :
    ∃ ε : ℚ, 0 < ε ∧
      ρ * ((ε : ℝ) * B + L * n) < (ε : ℝ) * B + T * n := by
  let gap := (T - ρ * L) * n
  let K := (ρ - 1) * B
  have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hgap) hn
  let upper := if 0 < K then gap / K else 1
  have hupper : 0 < upper := by
    dsimp only [upper]
    split
    · exact div_pos hgap_pos ‹0 < K›
    · norm_num
  obtain ⟨ε,hε,hεu⟩ := exists_pos_rat_lt hupper
  have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
  have hsmall : (ε : ℝ) * K < gap := by
    by_cases hK : 0 < K
    · have hu : upper = gap / K := if_pos hK
      rw [hu] at hεu
      exact (lt_div_iff₀ hK).mp hεu
    · have hK' : K ≤ 0 := le_of_not_gt hK
      exact (mul_nonpos_of_nonneg_of_nonpos hεreal.le hK').trans_lt hgap_pos
  refine ⟨ε,by exact_mod_cast hε,?_⟩
  dsimp only [gap,K] at hsmall
  nlinarith

/-- The metric gap approaches `12 / 11`. Each side has a strict exchange. -/
theorem metric_gap {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {ρ : ℝ} (hρ : ρ < 12 / 11) :
    ∃ ε : ℚ, 0 < ε ∧
      ∃ (y : V I → V I → ℝ) (r : V I) (l : List (V I)),
        IsLPOptimum (PrismScale.cost t (ε : ℝ) 1) y ∧
        IsTour r l ∧
        (∀ a m, IsTour a m →
          pathCost (PrismScale.cost t (ε : ℝ) 1) r l r ≤
            pathCost (PrismScale.cost t (ε : ℝ) 1) a m a) ∧
        ρ * objective (PrismScale.cost t (ε : ℝ) 1) y <
          pathCost (PrismScale.cost t (ε : ℝ) 1) r l r ∧
        (∀ P ∈ t.prismExpand.sides, ∀ u x v z : V I,
          u ∉ P → x ∉ P → v ∈ P → z ∈ P → u ≠ x → v ≠ z →
          PrismScale.cost t (ε : ℝ) 1 u x + PrismScale.cost t (ε : ℝ) 1 v z <
            PrismScale.cost t (ε : ℝ) 1 u v + PrismScale.cost t (ε : ℝ) 1 x z) := by
  obtain ⟨i,hi⟩ := t.leaves_nonempty
  letI : Nonempty I := ⟨i⟩
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hconst : ρ * 11 < 12 := by
    norm_num at hρ ⊢
    linarith
  obtain ⟨ε,hε,hgap⟩ := exists_rational_ratio hn hconst
  have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨⟨y,hy,hyval⟩,⟨r,l,htour,htourval,hopt⟩⟩ :=
    PrismScale.exact_optima ht hc hεreal (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨ε,hε,y,r,l,hy,htour,hopt,?_,?_⟩
  · rw [hyval,htourval]
    norm_num at hgap ⊢
    exact hgap
  · intro P hP u x v z hu hx hv hz hux hvz
    exact PrismExchange.sides_exchange ht hc hP hεreal zero_le_one (by linarith)
      hu hx hv hz hux hvz

/-- The certified solver accepts the rational metric witness and attains its tour optimum. -/
theorem metric_gap_checked [LinearOrder (V I)] {t : BinTree I}
    (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {ρ : ℝ} (hρ : ρ < 12 / 11) :
    ∃ (ε : ℚ) (q : V I → V I → ℚ) (y : V I → V I → ℝ)
        (r : V I) (s : List (V I)),
      0 < ε ∧
      (∀ u v, (q u v : ℝ) = PrismScale.cost t (ε : ℝ) 1 u v) ∧
      TourDecomposition.accepts t.prismExpand (fun _ => ∅) 0 q = true ∧
      TourDecomposition.solveChecked t.prismExpand (fun _ => ∅) 0 q r = some s ∧
      IsLPOptimum (PrismScale.cost t (ε : ℝ) 1) y ∧
      IsTour r s ∧
      (∀ l, IsTour r l →
        pathCost (fun u v => (q u v : ℝ)) r s r ≤
          pathCost (fun u v => (q u v : ℝ)) r l r) ∧
      ρ * objective (PrismScale.cost t (ε : ℝ) 1) y <
        pathCost (fun u v => (q u v : ℝ)) r s r := by
  obtain ⟨ε,hε,y,r,l,hy,htour,hopt,hratio,hexchange⟩ := metric_gap ht hc hρ
  let q := rationalCost t ε 1
  have hcast (u v : V I) : (q u v : ℝ) = PrismScale.cost t (ε : ℝ) 1 u v := by
    simp [q]
  have hsymm (u v : V I) : q u v = q v u := by
    apply (Rat.cast_injective (α := ℝ))
    rw [hcast,hcast,PrismScale.symm t (ε : ℝ) 1 u v]
  let ord : LinearOrder (V I) := inferInstance
  let prodDec : DecidableEq (V I) := fun a b => instDecidableEqProd a b
  have hdec : ord.toDecidableEq = prodDec := Subsingleton.elim _ _
  have haccept : TourDecomposition.accepts t.prismExpand (fun _ => ∅) 0 q = true := by
    apply (TourDecomposition.accepts_iff _ _ _ _).mpr
    have hd : @BinTree.DisjointSubtrees (V I) ord.toDecidableEq t.prismExpand := by
      rw [hdec]
      exact prismExpand_disjointSubtrees ht
    have hu : @BinTree.leaves (V I) ord.toDecidableEq t.prismExpand = univ := by
      rw [hdec]
      exact prismExpand_leaves_univ hc
    refine ⟨hd,hu,hsymm,?_,?_⟩
    · intro P _
      simp
    · intro P hP u v x z hu hx hv hz _ _ _ _ hux hvz
      have hP' : P ∈ t.prismExpand.sides := by
        rw [hdec] at hP
        exact hP
      have he := hexchange P hP' u x v z hu hx hv hz hux hvz
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_add,hcast] using he.le
  have hisSome := TourDecomposition.solveChecked_isSome
    t.prismExpand (fun _ => ∅) 0 q r
  rw [haccept] at hisSome
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (by simpa using hisSome)
  obtain ⟨hstour,hsopt⟩ := TourDecomposition.solveChecked_sound hs
  have hsame : pathCost (fun u v => (q u v : ℝ)) r s r =
      pathCost (PrismScale.cost t (ε : ℝ) 1) r l r := by
    apply le_antisymm
    · simpa only [hcast] using hsopt l htour
    · simpa only [hcast] using hopt r s hstour
  refine ⟨ε,q,y,r,s,hε,hcast,haccept,hs,hy,hstour,hsopt,?_⟩
  rw [hsame]
  exact hratio

/-- Without the AB term, the metric gap approaches `10 / 9`.
Each optimum gives weight two to the cut of each proper expanded subtree. -/
theorem metric_gap_without_ab {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ρ : ℝ} (hρ : ρ < 10 / 9) :
    ∃ ε : ℚ, 0 < ε ∧
      ∃ (y : V I → V I → ℝ) (r : V I) (l : List (V I)),
        IsLPOptimum (PrismScale.cost t (ε : ℝ) 0) y ∧
        IsTour r l ∧
        (∀ a m, IsTour a m →
          pathCost (PrismScale.cost t (ε : ℝ) 0) r l r ≤
            pathCost (PrismScale.cost t (ε : ℝ) 0) a m a) ∧
        ρ * objective (PrismScale.cost t (ε : ℝ) 0) y <
          pathCost (PrismScale.cost t (ε : ℝ) 0) r l r ∧
        (∀ z : V I → V I → ℝ,
          IsLPOptimum (PrismScale.cost t (ε : ℝ) 0) z →
          ∀ P ∈ family t, cutWeight z P = 2) ∧
        (∀ a m, IsTour a m →
          (∀ b n, IsTour b n →
            pathCost (PrismScale.cost t (ε : ℝ) 0) a m a ≤
              pathCost (PrismScale.cost t (ε : ℝ) 0) b n b) →
          ∀ P ∈ family t, crossing (fun v => decide (v ∈ P)) a m a = 2) := by
  obtain ⟨i,hi⟩ := t.leaves_nonempty
  letI : Nonempty I := ⟨i⟩
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hconst : ρ * 9 < 10 := by
    norm_num at hρ ⊢
    linarith
  obtain ⟨ε,hε,hgap⟩ := exists_rational_ratio hn hconst
  have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨⟨y,hy,hyval⟩,⟨r,l,htour,htourval,hopt⟩⟩ :=
    PrismScale.exact_optima ht hc hεreal (by norm_num : (0 : ℝ) ≤ 0)
  refine ⟨ε,hε,y,r,l,hy,htour,hopt,?_,?_,?_⟩
  · rw [hyval,htourval]
    norm_num at hgap ⊢
    exact hgap
  · intro z hz
    exact PrismScale.lp_optimal_all_cuts ht hc hεreal (by norm_num) hz
  · intro a m ham hom
    exact PrismScale.tour_optimal_all_cuts ht hc hεreal (by norm_num) ham hom

#print axioms metric_gap
#print axioms metric_gap_checked
#print axioms metric_gap_without_ab
end
end PrismLimits
