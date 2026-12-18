import MetricDetours
import SubtourVertex
import Mathlib.Analysis.Convex.KreinMilman

/-!
# A common shortcut factor for a convex hull

At a fixed factor the arm equations and the subset bounds are linear.
A closed convex image extends the test from extreme points to all real subtour points.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem combine_pairs {x y : V → V → ℝ} {P Q : V → V → V → ℝ}
    (hp : Paired x P) (hq : Paired y Q)
    (dp : ∀ S ∈ sides V, defect P S ≤ 0) (dq : ∀ S ∈ sides V, defect Q S ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Paired (a • x + b • y) (a • P + b • Q) ∧
      ∀ S ∈ sides V, defect (a • P + b • Q) S ≤ 0 := by
  have he (v i) : used (a • P + b • Q) v i = (a • x + b • y) v i := by
    simp only [used, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [← used, ← used, hp.2, hq.2]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, he⟩, ?_⟩
  · exact fun v i j => add_nonneg (mul_nonneg ha (hp.1.nonneg v i j))
      (mul_nonneg hb (hq.1.nonneg v i j))
  · intro v i j
    simp only [Pi.add_apply, Pi.smul_apply, hp.1.symm v i j, hq.1.symm v i j]
  · intro v i
    simp [hp.1.diag, hq.1.diag]
  · intro v i
    simp [he]
  · intro S hS
    simp [ProtectedCut] at hS
  intro S hS
  have hid : defect (a • P + b • Q) S = a * defect P S + b * defect Q S := by
    simp only [defect, tripleMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum]
    linear_combination 2 * ((S.card : ℝ) - 2) * hab
  rw [hid]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (dp S hS))
    (mul_nonpos_of_nonneg_of_nonpos hb (dq S hS))

/-- Two balanced mixtures at one input give each factor between their factors.
Their pairings can differ. -/
theorem balanced_between {r : V} {x : V → V → ℝ} {s u t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (h₁ : ∃ P, Paired x P ∧ (∀ S ∈ sides V, defect P S ≤ 0) ∧
      mix x P s ∈ convexHull ℝ (points r))
    (h₂ : ∃ Q, Paired x Q ∧ (∀ S ∈ sides V, defect Q S ≤ 0) ∧
      mix x Q u ∈ convexHull ℝ (points r)) :
    ∃ T, Paired x T ∧ (∀ S ∈ sides V, defect T S ≤ 0) ∧
      mix x T t ∈ convexHull ℝ (points r) := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact h₁
  have ht := hs.trans_lt hlt
  have hm : t ∈ segment ℝ s u := by
    rw [segment_eq_Icc (hst.trans htu)]
    exact ⟨hst, htu⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hm
  change a * s + b * u = t at he
  obtain ⟨P, hp, dp, hpμ⟩ := h₁
  obtain ⟨Q, hq, dq, hqμ⟩ := h₂
  have hsum : a * s / t + b * u / t = 1 := by
    rw [← add_div, he, div_self ht.ne']
  obtain ⟨hpair, hd⟩ := combine_pairs hp hq dp dq (div_nonneg (mul_nonneg ha hs) ht.le)
    (div_nonneg (mul_nonneg hb (ht.le.trans htu)) ht.le) hsum
  rw [show (a * s / t) • x + (b * u / t) • x = x by rw [← add_smul, hsum, one_smul]] at hpair
  refine ⟨_, hpair, hd, ?_⟩
  have hmix := convex_convexHull ℝ (points r) hpμ hqμ ha hb hab
  convert hmix using 1
  funext i j
  simp only [mix, joined, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have hbase : (1 - t) * x i j = a * ((1 - s) * x i j) + b * ((1 - u) * x i j) := by
    linear_combination x i j * he - x i j * hab
  rw [hbase]
  field_simp
  ring

/-- A common factor on all extreme points suffices for the real subtour polytope. -/
theorem balanced_extreme_suffices (r : V) (s : ℝ)
    (h : ∀ x ∈ Set.extremePoints ℝ {x : V → V → ℝ | SubtourFeasible x},
      ∃ P, Paired x P ∧ (∀ S ∈ sides V, defect P S ≤ 0) ∧
        mix x P s ∈ convexHull ℝ (points r)) :
    ∀ x, SubtourFeasible x → ∃ P, Paired x P ∧ (∀ S ∈ sides V, defect P S ≤ 0) ∧
      mix x P s ∈ convexHull ℝ (points r) := by
  let A := {x : V → V → ℝ | SubtourFeasible x ∧
    ∃ P, Paired x P ∧ (∀ S ∈ sides V, defect P S ≤ 0) ∧ mix x P s ∈ convexHull ℝ (points r)}
  have hv : Convex ℝ A := by
    rintro x ⟨hx, P, hp, dp, hpμ⟩ y ⟨hy, Q, hq, dq, hqμ⟩ a b ha hb hab
    obtain ⟨hpair, hd⟩ := combine_pairs hp hq dp dq ha hb hab
    refine ⟨subtourFeasible_convex hx hy ha hb hab, _, hpair, hd, ?_⟩
    convert convex_convexHull ℝ (points r) hpμ hqμ ha hb hab using 1
    funext i j
    simp only [mix, joined, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    ring
  let K : Set (V → V → V → ℝ) :=
    Set.Icc (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 2) ∩
    ((⋂ v, ⋂ i, ⋂ j, {P | P v i j = P v j i}) ∩
     (⋂ v, ⋂ i, {P | P v i i = 0}) ∩
     (⋂ S ∈ sides V, {P | defect P S ≤ 0}) ∩
     {P | SubtourFeasible (used P)} ∩
     {P | mix (used P) P s ∈ convexHull ℝ (points r)})
  have hu : Continuous (used (V := V)) := by unfold used; fun_prop
  have hk : IsCompact K := by
    apply isCompact_Icc.inter_right
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
    · exact isClosed_iInter fun v => isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun v => isClosed_iInter fun i =>
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le (by unfold defect tripleMass; fun_prop) continuous_const
    · exact isCompact_subtourFeasible.isClosed.preimage hu
    · exact (points_finite r).isCompact_convexHull.isClosed.preimage
        (show Continuous (fun P => mix (used P) P s) by unfold mix used joined; fun_prop)
  have hA : A = used '' K := by
    ext x
    simp only [Set.mem_image, K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, P, hp, hd, hm⟩
      have he : used P = x := funext fun v => funext (hp.2 v)
      exact ⟨P, ⟨partialTurns_mem_Icc hx ∅ hp.1,
        ⟨⟨⟨⟨hp.1.symm, hp.1.diag⟩, hd⟩, he.symm ▸ hx⟩, by rw [he]; exact hm⟩⟩, he⟩
    · rintro ⟨P, ⟨hb, ⟨⟨⟨⟨hs, hz⟩, hd⟩, hx⟩, hm⟩⟩, rfl⟩
      refine ⟨hx, P, ⟨⟨hb.1, hs, hz, ?_, ?_⟩, fun _ _ => rfl⟩, hd, hm⟩
      · intro v i
        simp
      · intro S hS
        simp [ProtectedCut] at hS
  have hclosed : IsClosed A := hA.symm ▸ (hk.image hu).isClosed
  have hi := closure_minimal (convexHull_min (fun x hx => show x ∈ A from ⟨hx.1, h x hx⟩) hv)
    hclosed
  rw [closure_convexHull_extremePoints isCompact_subtourFeasible subtourFeasible_convex] at hi
  exact fun _ hx => (hi hx).2

/-- A balanced mixture gives the signed cost bound with triangles only on support arms. -/
theorem Paired.support_bound {x : V → V → ℝ} {P : V → V → V → ℝ} {s : ℝ} {r : V}
    (hp : Paired x P) (hx : SubtourFeasible x)
    (hd : ∀ S ∈ sides V, defect P S ≤ 0) (hs : 0 ≤ s)
    (hm : mix x P s ∈ convexHull ℝ (points r)) :
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ v a b, a ≠ b → 0 < x v a → 0 < x v b → c a b ≤ c v a + c v b) →
        ∃ z ∈ points r, objective c z ≤ (1 + s) * objective c x := by
  rw [← (hp.loss_bounds hx hd).1.mix_residual hx s] at hm
  let T := fun v a b => s * P v a b
  have hn (v a b : V) : 0 ≤ T v a b := mul_nonneg hs (hp.1.nonneg v a b)
  have hz (v a : V) : T v a a = 0 := by simp [T, hp.1.diag]
  have ht (v a b : V) : T v a b = T v b a := by simp only [T, hp.1.symm v a b]
  obtain ⟨hzero, htotal⟩ := detour_totals hx hn hz (hull_feasible hm)
  apply (support_detours_iff r hx (1+s)).mpr
  refine ⟨T, hn, ht, hz, hzero, ?_, htotal, hm⟩
  have harm (v a b : V) (h : 0 < T v a b) : 0 < x v a := by
    have hle : P v a b ≤ used P v a :=
      single_le_sum (fun i _ => hp.1.nonneg v a i) (mem_univ b)
    rw [hp.2] at hle
    exact (pos_of_mul_pos_right h hs).trans_le hle
  exact fun v a b h => ⟨harm v a b h, harm v b a ((ht v a b) ▸ h)⟩

/-- The lower endpoint can change with the extreme point.
The two endpoint tests imply a balanced mixture at each factor in the common interval. -/
theorem balanced_interval_of_extremes (r : V) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (h : ∀ x ∈ Set.extremePoints ℝ {x : V → V → ℝ | SubtourFeasible x},
      ∃ v, 0 ≤ v ∧ v ≤ s ∧
        (∃ P, Paired x P ∧ (∀ S ∈ sides V, defect P S ≤ 0) ∧
          mix x P v ∈ convexHull ℝ (points r)) ∧
        (∃ Q, Paired x Q ∧ (∀ S ∈ sides V, defect Q S ≤ 0) ∧
          mix x Q u ∈ convexHull ℝ (points r))) :
    ∀ x, SubtourFeasible x → ∃ T, Paired x T ∧ (∀ S ∈ sides V, defect T S ≤ 0) ∧
      mix x T t ∈ convexHull ℝ (points r) := by
  apply balanced_extreme_suffices
  intro x hx
  obtain ⟨_, hv, hvs, h₁, h₂⟩ := h x hx
  exact balanced_between hv (hvs.trans hst) htu h₁ h₂

#print axioms Paired.support_bound
#print axioms balanced_interval_of_extremes
#print axioms balanced_extreme_suffices
#print axioms balanced_between

end
end FractionalCuts
