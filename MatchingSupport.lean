import MatchingExtreme
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Support of an extreme matching matrix

The point has no tight nontrivial odd cut.
At an extreme point, the support and row sums specify a unique symmetric matrix. The Birkhoff theorem
then gives the matrix as the sum of a permutation and its transpose.
-/

namespace OddMatching
open Finset FractionalCuts Filter Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem Point.even (hx : Point x) : Even (Fintype.card V) := by
  by_contra h
  have ho := hx.odd univ (by simpa using Nat.not_even_iff_odd.mp h)
  norm_num [cutWeight,crossWeight] at ho

private theorem rigid (he : x ∈ Set.extremePoints ℝ {z | Point z})
    (y : V → V → ℝ) (hs : ∀ a b, y a b = y b a)
    (hr : ∀ a, ∑ b, y a b = 2) (hz : ∀ a b, x a b = 0 → y a b = 0)
    (hc : ∀ S : Finset V, Odd S.card → cutWeight x S = 2 → cutWeight y S = 2) : y = x := by
  have hx : Point x := he.1
  let z := fun (t : ℝ) (a b : V) => x a b + t * (y a b - x a b)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, 0 ≤ z t a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : x a b = 0
    · exact Eventually.of_forall fun t => by simp [z,h,hz a b h]
    have hpos : 0 < z 0 a b := by simpa [z] using lt_of_le_of_ne (hx.nonneg a b) (Ne.symm h)
    have hcont : Continuous fun t => z t a b := by unfold z; fun_prop
    exact ((hcont.tendsto 0).eventually (eventually_gt_nhds hpos)).mono fun _ hv => hv.le
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), ∀ S : Finset V, Odd S.card → 2 ≤ cutWeight (z t) S := by
    refine eventually_all.mpr fun S => ?_
    by_cases hs : Odd S.card
    · rcases (hx.odd S hs).eq_or_lt with h|h
      · have hsum (t : ℝ) : cutWeight (z t) S =
            cutWeight x S + t * (cutWeight y S - cutWeight x S) := by
          simp only [cutWeight,crossWeight,z,sum_add_distrib,← mul_sum,sum_sub_distrib]
        exact Eventually.of_forall fun t _ => by rw [hsum,hc S hs h.symm,← h]; simp
      · have hcont : Continuous fun t => cutWeight (z t) S := by
          unfold cutWeight crossWeight z
          fun_prop
        have hv : 2 < cutWeight (z 0) S := by simpa [z] using h
        exact ((hcont.tendsto 0).eventually (eventually_gt_nhds hv)).mono fun _ h _ => h.le
    exact Eventually.of_forall fun _ h => (hs h).elim
  have hall : ∀ᶠ t in 𝓝 (0:ℝ), Point (z t) := by
    filter_upwards [hn,ho] with t ht hu
    refine ⟨fun a b => by simp [z,hs a b,hx.symm a b],fun a => ?_,ht,fun a => ?_,hu⟩
    · simp [z,hx.diag,hz a a (hx.diag a)]
    · simp [z,sum_add_distrib,← mul_sum,sum_sub_distrib,hr,hx.row]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.neg.tendsto (0:ℝ))
  have hpair := (hall.and (hneg.eventually hall)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨h1,h2⟩,ht⟩ := (hpair.and hpos).exists
  have hseg : x ∈ openSegment ℝ (z t) (z (-t)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext a b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,z]
    ring
  have ht' : z t = x := (he.2 h1 h2 hseg).1
  funext a b
  have h := congrFun (congrFun ht' a) b
  exact sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp h)).resolve_left ht.ne')

theorem rigid_support (he : x ∈ Set.extremePoints ℝ {z | Point z})
    (hc : ∀ S : Finset V, Odd S.card → cutWeight x S = 2 → S.card = 1 ∨ Sᶜ.card = 1)
    (y : V → V → ℝ) (hs : ∀ a b, y a b = y b a)
    (hr : ∀ a, ∑ b, y a b = 2) (hz : ∀ a b, x a b = 0 → y a b = 0) : y = x := by
  have hx : Point x := he.1
  have hv (a : V) : cutWeight y {a} = 2 := by
    simp only [cutWeight,crossWeight,sum_singleton,compl_singleton]
    have hp := hr a
    rw [← add_sum_erase _ _ (mem_univ a),hz a a (hx.diag a),zero_add] at hp
    exact hp
  apply rigid he y hs hr hz
  intro S hodd ht
  rcases hc S hodd ht with h|h
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    exact hv a
  obtain ⟨a,h⟩ := card_eq_one.mp h
  rw [← cutWeight_compl hs,h,hv]

theorem Point.support_perm (hx : Point x) :
    ∃ σ : Equiv.Perm V, ∀ i, 0 < x i (σ i) := by
  let M := Matrix.of fun i j => x i j / 2
  have hM : M ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (hx.nonneg i j) (by norm_num),?_,?_⟩
    · intro i
      norm_num [M,← sum_div,hx.row]
    · intro j
      simp only [M,Matrix.of_apply]
      simp_rw [hx.symm _ j,← sum_div,hx.row]
      norm_num
  obtain ⟨w,hw,hs,hm⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  obtain ⟨σ,hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra! h
    have hh := sum_nonpos (s := univ) (f := w) (fun i _ => h i)
    linarith
  refine ⟨σ,fun i => ?_⟩
  have ht := congrArg (fun X : Matrix V V ℝ => X i (σ i)) hm
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,M,Matrix.of_apply] at ht
  have hu : 0 < ∑ τ : Equiv.Perm V, w τ * τ.permMatrix ℝ i (σ i) := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun τ => w τ * τ.permMatrix ℝ i (σ i))
      (fun τ _ => mul_nonneg (hw τ) (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic))
        (mem_univ σ))
    simpa [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply] using hσ
  rw [ht] at hu
  linarith

#print axioms rigid_support
#print axioms Point.support_perm
end
end OddMatching
