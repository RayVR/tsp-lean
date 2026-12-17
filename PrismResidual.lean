import PrismWeights
import LiftedSubtour

namespace PrismForest
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Residual endpoint weights join different path components. -/
noncomputable def residual {S : Finset (V I × V I)} (hS : Valid S) : V I → V I → ℝ :=
  FreeEndpoints.y (comp S) (firstEnd hS) (lastEnd hS) Prod.snd

omit [Fintype I] [DecidableEq I] in
private theorem fixedWeight_le_one (S : Finset (V I × V I)) (u v : V I) :
    fixedWeight S u v ≤ 1 := by
  classical
  unfold fixedWeight
  split_ifs <;> simp

/-- The fixed and residual weights give a feasible subtour point. -/
theorem Valid.feasible_add {S : Finset (V I × V I)} (hS : Valid S)
    (hmixed : 3 ≤
      (FreeEndpoints.mixed (firstEnd hS) (lastEnd hS) Prod.snd).card) :
    LiftedSubtour.feasible 1
      (fun u v => (fixedWeight S u v : ℝ) + residual hS u v) := by
  let w : V I → V I → ℝ := fun u v => (fixedWeight S u v : ℝ)
  let y : V I → V I → ℝ := residual hS
  have hy_nonneg : ∀ u v, 0 ≤ y u v :=
    FreeEndpoints.y_nonneg hmixed
  have hy_symm : ∀ u v, y u v = y v u :=
    FreeEndpoints.y_symm (comp S) (firstEnd hS) (lastEnd hS) Prod.snd
  have hy_le_one : ∀ u v, y u v ≤ 1 :=
    FreeEndpoints.y_le_one hS.comp_firstEnd hS.comp_lastEnd hmixed
  have hy_comp : ∀ {u v}, comp S u = comp S v → y u v = 0 :=
    fun h => FreeEndpoints.y_eq_zero_of_comp_eq
      (comp S) (firstEnd hS) (lastEnd hS) Prod.snd h
  have hrow : ∀ u : V I, (∑ v : V I, (w u v + y u v)) = 2 := by
    intro u
    rw [sum_add_distrib]
    by_cases hu : free S u
    · have hw : ∑ v : V I, w u v = 1 := by
        change ∑ v : V I, (fixedWeight S u v : ℝ) = 1
        rw [← Nat.cast_sum,hS.fixedWeight_degree u,if_pos hu]
        norm_num
      have hy : ∑ v : V I, y u v = 1 :=
        FreeEndpoints.y_rowSum_eq_one hS.comp_firstEnd hS.comp_lastEnd
          hS.firstEnd_ne_lastEnd hmixed ((hS.mem_E_iff_free u).2 hu)
      rw [hw,hy]
      norm_num
    · have hw : ∑ v : V I, w u v = 2 := by
        change ∑ v : V I, (fixedWeight S u v : ℝ) = 2
        rw [← Nat.cast_sum,hS.fixedWeight_degree u,if_neg hu]
        norm_num
      have hy : ∑ v : V I, y u v = 0 :=
        FreeEndpoints.y_rowSum_eq_zero (comp S) (firstEnd hS) (lastEnd hS)
          Prod.snd (fun h => hu ((hS.mem_E_iff_free u).1 h))
      rw [hw,hy]
      norm_num
  refine
    { nonneg_q := by norm_num
      nonneg_x := ?_
      le_q := ?_
      symm := ?_
      diag := ?_
      row_sum := ?_
      subtour := ?_ }
  · intro u v
    change 0 ≤ w u v + y u v
    exact add_nonneg (Nat.cast_nonneg _) (hy_nonneg u v)
  · intro u v
    change w u v + y u v ≤ 1
    by_cases hw : fixedWeight S u v = 0
    · simp only [w,hw,Nat.cast_zero,zero_add]
      exact hy_le_one u v
    · have hwpos : 0 < fixedWeight S u v := Nat.pos_of_ne_zero hw
      have hy : y u v = 0 := hy_comp (fixedWeight_comp hwpos)
      rw [hy,add_zero]
      simp only [w]
      have hle := fixedWeight_le_one S u v
      exact_mod_cast hle
  · intro u v
    change w u v + y u v = w v u + y v u
    rw [hy_symm u v]
    simp only [w]
    rw [fixedWeight_symm S u v]
  · intro u
    change w u u + y u u = 0
    rw [hy_comp rfl]
    simp only [w,hS.fixedWeight_diag]
    norm_num
  · intro u
    simpa [w,y] using hrow u
  · intro f hf
    have hcut : 2 ≤ PathSubtour.cut (w + y) f :=
      PathSubtour.two_le_cut_add hS.comp_firstEnd hS.comp_lastEnd hy_nonneg hy_symm
        (fun u v huv => FreeEndpoints.y_supp
          (comp S) (firstEnd hS) (lastEnd hS) Prod.snd (by simpa [y] using huv))
        (FreeEndpoints.y_rowSum_eq_one_a hS.comp_firstEnd hS.comp_lastEnd
          hS.firstEnd_ne_lastEnd hmixed)
        (FreeEndpoints.y_rowSum_eq_one_b hS.comp_firstEnd hS.comp_lastEnd
          hS.firstEnd_ne_lastEnd hmixed)
        (fun g => by
          simpa [PathSubtour.pathCharge,PathSubtour.ConstOnComp,PathSubtour.cut,w] using
            hS.path_parity_cut_bound g)
        (fun _ hg => FreeEndpoints.two_le_cut_comp hS.comp_firstEnd hS.comp_lastEnd
          hS.firstEnd_ne_lastEnd hmixed hg)
        (FreeEndpoints.three_le_card_C hmixed) f hf
    simpa [PathSubtour.cut,w,y,Pi.add_apply,sum_filter] using hcut

/-- A nonnegative scale preserves feasibility of the combined weights. -/
theorem Valid.feasible_add_scaled {S : Finset (V I × V I)} (hS : Valid S)
    (hmixed : 3 ≤
      (FreeEndpoints.mixed (firstEnd hS) (lastEnd hS) Prod.snd).card)
    {q : ℝ} (hq : 0 ≤ q) :
    LiftedSubtour.feasible q
      (fun u v => q * ((fixedWeight S u v : ℝ) + residual hS u v)) := by
  let x : V I → V I → ℝ :=
    fun u v => (fixedWeight S u v : ℝ) + residual hS u v
  have hx : LiftedSubtour.feasible 1 x := hS.feasible_add hmixed
  refine
    { nonneg_q := hq
      nonneg_x := fun u v => mul_nonneg hq (hx.nonneg_x u v)
      le_q := ?_
      symm := ?_
      diag := ?_
      row_sum := ?_
      subtour := ?_ }
  · intro u v
    change q * x u v ≤ q
    exact (mul_le_mul_of_nonneg_left (hx.le_q u v) hq).trans_eq (mul_one q)
  · intro u v
    change q * x u v = q * x v u
    rw [hx.symm u v]
  · intro u
    change q * x u u = 0
    rw [hx.diag u,mul_zero]
  · intro u
    rw [← mul_sum,hx.row_sum u]
    ring
  · intro f hf
    have hbase := hx.subtour f hf
    have hmul : q * (2 * 1) ≤ q *
        ((1 / 2 : ℝ) * ∑ i : V I,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j) :=
      mul_le_mul_of_nonneg_left hbase hq
    calc
      2 * q = q * (2 * 1) := by ring
      _ ≤ q * ((1 / 2 : ℝ) * ∑ i : V I,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j) := hmul
      _ = (1 / 2 : ℝ) * ∑ i : V I,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), q * x i j := by
        simp only [mul_sum]
        ring_nf

#print axioms Valid.feasible_add
#print axioms Valid.feasible_add_scaled
end
end PrismForest
