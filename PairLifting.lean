import CombGap
import PairMarginals
import PairOrder
import TightConditioning
import TourMoments

namespace PairLifting
open Finset FractionalCuts LiftedSubtour PairCycle SelectedCutTours

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
private theorem objective_add_point (c x y : (I × Bool) → (I × Bool) → ℝ) :
    objective c (fun u v => x u v + y u v) = objective c x + objective c y := by
  unfold objective
  simp_rw [mul_add,sum_add_distrib]
  ring

theorem column_nonempty (i : I) : (CombGap.column i).Nonempty :=
  ⟨(i,false),by simp [CombGap.column]⟩

private theorem column_eq_pair (i : I) :
    CombGap.column i = {(i,false),(i,true)} := by
  ext ⟨j,b⟩
  cases b <;> simp

/-- Two columns are a proper set when the instance has three columns. -/
theorem columns_union_proper (hcard : 3 ≤ Fintype.card I) (i j : I) :
    CombGap.column i ∪ CombGap.column j ≠ univ := by
  have hne : ({i,j} : Finset I) ≠ univ := by
    intro heq
    have hc := congrArg Finset.card heq
    simp only [card_univ] at hc
    have hp : ({i,j} : Finset I).card ≤ 2 := by
      have hi := card_insert_le i ({j} : Finset I)
      simpa using hi
    omega
  obtain ⟨k,_,hk⟩ := exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)
  intro heq
  have hm : (k,false) ∈ CombGap.column i ∪ CombGap.column j := by
    rw [heq]
    exact mem_univ _
  simp only [mem_union,CombGap.in_column] at hm
  exact hk (by simpa [mem_insert,mem_singleton,eq_comm] using hm)

/-- Each column is proper when the instance has three columns. -/
theorem column_proper (hcard : 3 ≤ Fintype.card I) (i : I) :
    CombGap.column i ≠ univ := by
  intro heq
  apply columns_union_proper hcard i i
  simp [heq]

/-- The four initial-link conditionings reconstruct each base edge value. -/
theorem conditional_sum {m : Finset ((I × Bool) × (I × Bool)) → ℝ}
    (hm : Signed 1 m) {r j : I} (hrj : r ≠ j)
    (hproper : CombGap.column r ∪ CombGap.column j ≠ univ)
    (hr : cutWeight (fun u v => m {(u,v)}) (CombGap.column r) = 2)
    (hj : cutWeight (fun u v => m {(u,v)}) (CombGap.column j) = 2)
    (hU : cutWeight (fun u v => m {(u,v)})
      (CombGap.column r ∪ CombGap.column j) = 2)
    (u v : I × Bool) :
    (∑ b : Bool, ∑ b' : Bool,
      m {((r,!b),(j,b')),(u,v)}) = m {(u,v)} := by
  have hs := hm.three_sides (column_nonempty r) (column_nonempty j)
    (PairMarginals.columns_disjoint hrj) hproper hr hj hU (S := {(u,v)}) (by simp)
  have hcross := hs.1
  simpa [crossWeight,column_eq_pair,Fintype.sum_bool,add_comm,add_left_comm,add_assoc]
    using hcross

/-- The four initial-link moment weights sum to one. -/
theorem initial_weights_sum {m : Finset ((I × Bool) × (I × Bool)) → ℝ}
    (hm : Signed 1 m) {r j : I} (hrj : r ≠ j)
    (hproper : CombGap.column r ∪ CombGap.column j ≠ univ)
    (hr : cutWeight (fun u v => m {(u,v)}) (CombGap.column r) = 2)
    (hj : cutWeight (fun u v => m {(u,v)}) (CombGap.column j) = 2)
    (hU : cutWeight (fun u v => m {(u,v)})
      (CombGap.column r ∪ CombGap.column j) = 2) :
    (∑ b : Bool, ∑ b' : Bool, m {((r,!b),(j,b'))}) = 1 := by
  have hs := hm.three_sides (column_nonempty r) (column_nonempty j)
    (PairMarginals.columns_disjoint hrj) hproper hr hj hU (S := ∅) (by simp)
  have hcross := hs.1
  simpa [crossWeight,column_eq_pair,Fintype.sum_bool,hm.normalized,add_comm,
    add_left_comm,add_assoc] using hcross

/-- The four conditional objectives sum to the base objective. -/
theorem conditional_objective_sum {m : Finset ((I × Bool) × (I × Bool)) → ℝ}
    (hm : Signed 1 m) {r j : I} (hrj : r ≠ j)
    (hproper : CombGap.column r ∪ CombGap.column j ≠ univ)
    (hr : cutWeight (fun u v => m {(u,v)}) (CombGap.column r) = 2)
    (hj : cutWeight (fun u v => m {(u,v)}) (CombGap.column j) = 2)
    (hU : cutWeight (fun u v => m {(u,v)})
      (CombGap.column r ∪ CombGap.column j) = 2)
    (c : (I × Bool) → (I × Bool) → ℝ) :
    (∑ b : Bool, ∑ b' : Bool,
      objective c (fun u v => m {((r,!b),(j,b')),(u,v)})) =
        objective c (fun u v => m {(u,v)}) := by
  simp only [Fintype.sum_bool]
  rw [← objective_add_point,← objective_add_point,← objective_add_point]
  congr 1
  funext u v
  have hsum := conditional_sum hm hrj hproper hr hj hU u v
  simpa only [Fintype.sum_bool,Bool.not_false,Bool.not_true] using hsum

private theorem conditioned_objective_bound
    {m : Finset ((I × Bool) × (I × Bool)) → ℝ} (hm : Signed 1 m)
    (hcard : 3 ≤ Fintype.card I)
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (r j : I) (tail : List I)
    (hcycle : PairMarginals.IsSeparatedCycle r (j :: tail))
    (hcolumn : ∀ i, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2)
    (hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v => m {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2)
    (b b' : Bool) :
    let e : (I × Bool) × (I × Bool) := ((r,!b),(j,b'))
    let q := m {e}
    let x := fun u v => m {e,(u,v)}
    q * dpMinCost c r (j :: tail) ≤
      objective c x := by
  dsimp only
  let e : (I × Bool) × (I × Bool) := ((r,!b),(j,b'))
  let q := m {e}
  let x := fun u v => m {e,(u,v)}
  have hx : feasible q x := by
    simpa only [e,q,x,Finset.pair_comm] using hm.positive {e} (by simp)
  have hcolumn' : ∀ i, cutWeight x (CombGap.column i) = 2 * q := by
    intro i
    simpa only [e,q,x,Finset.pair_comm] using
      hm.tight (column_nonempty i) (column_proper hcard i)
      (hcolumn i) (S := {e}) (by simp)
  have hpair' : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q := by
    intro i k hik
    simpa only [e,q,x,Finset.pair_comm] using hm.tight
      ((column_nonempty i).mono subset_union_left)
      (columns_union_proper hcard i k) (hpair i k hik) (S := {e}) (by simp)
  have hfixed : x (r,!b) (j,b') = q := by
    simp [x,q,e]
  exact PairMarginals.dpMinCost_mul_le_objective_of_tight hx c hc r j tail hcycle
    hcolumn' hpair' b b' hfixed

private theorem aggregate_conditional_bounds
    {m : Finset ((I × Bool) × (I × Bool)) → ℝ} (hm : Signed 1 m)
    (c : I × Bool → I × Bool → ℝ) {r j : I} (hrj : r ≠ j)
    (hproper : CombGap.column r ∪ CombGap.column j ≠ univ)
    (hr : cutWeight (fun u v => m {(u,v)}) (CombGap.column r) = 2)
    (hj : cutWeight (fun u v => m {(u,v)}) (CombGap.column j) = 2)
    (hU : cutWeight (fun u v => m {(u,v)})
      (CombGap.column r ∪ CombGap.column j) = 2)
    (D : ℝ)
    (hbound : ∀ b b' : Bool,
      m {((r,!b),(j,b'))} * D ≤
        objective c (fun u v => m {((r,!b),(j,b')),(u,v)})) :
    D ≤ objective c (fun u v => m {(u,v)}) := by
  have hs : (∑ b : Bool, ∑ b' : Bool, m {((r,!b),(j,b'))} * D) ≤
      ∑ b : Bool, ∑ b' : Bool,
        objective c (fun u v => m {((r,!b),(j,b')),(u,v)}) :=
    sum_le_sum fun b _ => sum_le_sum fun b' _ => hbound b b'
  have hw := initial_weights_sum hm hrj hproper hr hj hU
  have ho := conditional_objective_sum hm hrj hproper hr hj hU c
  simp only [Fintype.sum_bool,Bool.not_false,Bool.not_true] at hs hw ho
  rw [ho] at hs
  have hwD := congrArg (fun z : ℝ => z * D) hw
  ring_nf at hwD
  linarith

/-- One signed level proves the exact fixed-cycle dynamic-program bound. -/
theorem signed_one_cycle_bound
    {m : Finset ((I × Bool) × (I × Bool)) → ℝ} (hm : Signed 1 m)
    (hcard : 3 ≤ Fintype.card I)
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (r j : I) (tail : List I)
    (hcycle : PairMarginals.IsSeparatedCycle r (j :: tail))
    (hcolumn : ∀ i, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2)
    (hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v => m {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2) :
    dpMinCost c r (j :: tail) ≤ objective c (fun u v => m {(u,v)}) := by
  have hrj : r ≠ j := hcycle.link_ne r j (by simp)
  apply aggregate_conditional_bounds hm c hrj (columns_union_proper hcard r j)
    (hcolumn r) (hcolumn j) (hpair r j (by simp))
  intro b b'
  exact conditioned_objective_bound hm hcard c hc r j tail hcycle hcolumn hpair b b'

#print axioms conditional_sum
#print axioms initial_weights_sum
#print axioms conditional_objective_sum
#print axioms conditioned_objective_bound
#print axioms aggregate_conditional_bounds
#print axioms signed_one_cycle_bound

end
end PairLifting
