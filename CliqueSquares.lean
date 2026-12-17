import CliqueFactor
import ThetaNetwork
import SmallWide

/-!
Each square test has a matrix factor for each clique.
A monomial of degree at most `d` uses at most `d` factors.
The sum of the variances of these factors bounds the number of mixed cliques.
-/

namespace ThetaFrame
open Finset OddConditioning CliqueMoments MatchingMatrices CliqueFactor TensorVariance
open Localizing

variable {H I T : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype T] {d k : ℕ} {σ : H × I → H × I}

omit [Fintype I] in
/-- Each clique gives its matching matrix to the moment matrix. -/
theorem moment_psd (hpsd : PSD d (tightMoment (I := I) k)) (σ : H × I → H × I) :
    PSD d (moment k (link σ)) := by
  intro T _ S y hS
  rw [quad_eq]
  apply quad_nonneg
  exact fun w => K_posSemidef hpsd fun i => (localPairs_card_le (S i) w).trans (hS i)

/-- The form for one edge in one clique, before division by the form of the square. -/
noncomputable def edgeForm (k : ℕ) (S : T → Finset (City H I × City H I)) (a : T → ℝ)
    (w : Bool × H) (u v : I) :=
  localQuad (family k S) a w (E k (fun i => localPairs (S i) w) u v)

omit [Fintype I] in
theorem edgeForm_nonneg (hpsd : PSD (d+1) (tightMoment (I := I) k))
    {S : T → Finset (City H I × City H I)} (hS : ∀ i, (S i).card ≤ d) (a : T → ℝ)
    (w : Bool × H) (u v : I) : 0 ≤ edgeForm k S a w u v := by
  have hs (z : Bool × H) (i) : (localPairs (S i) z).card ≤ d :=
    (localPairs_card_le (S i) z).trans (hS i)
  exact localQuad_nonneg (family k S)
    (fun z => K_posSemidef (psd_mono (Nat.le_succ d) hpsd) (hs z)) a w _
    (E_posSemidef hpsd (hs w) u v)

/-- If the cut weight is less than four, each side has less than `5*d + 16` mixed cliques. -/
private theorem mixed_bound [DecidableEq T] (hcard : Fintype.card I = 2*k+1)
    (hd : 2*(d+1) ≤ k) (hpsd : PSD (d+1) (tightMoment (I := I) k))
    {S : T → Finset (City H I × City H I)} (hS : ∀ i, (S i).card ≤ d) (o : T) (ho : S o = ∅)
    (a : T → ℝ) (hq : 0 < quad (family k S) a) (z : Bool) (g : H × I → Bool)
    (hl : (∑ v, localCut (fun i j => edgeForm k S a (z,v) i j / quad (family k S) a)
      (fun i => g (v,i))) < 4) :
    (univ.filter (fun v : H => ∃ i j : I, g (v,i) ≠ g (v,j))).card + 3 ≤ 5*d + 20 := by
  let U := univ.filter (fun v : H => ∃ i j : I, g (v,i) ≠ g (v,j))
  let M := U.image (Prod.mk z)
  let Q := family k S
  let q := quad Q a
  let C := fun w : Bool × H => R k (fun i => localPairs (S i) w) (fun u => g (w.2,u))
  have hs (w : Bool × H) (i) : (localPairs (S i) w).card ≤ d :=
    (localPairs_card_le (S i) w).trans (hS i)
  have hQ (w) : (Q w).PosSemidef :=
    K_posSemidef (psd_mono (Nat.le_succ d) hpsd) (hs w)
  have hz (w) : localPairs (S o) w = ∅ := by simp [ho]
  obtain ⟨s,hs',hsupp⟩ := CliqueFactor.support S
  have hcount := TensorVariance.count Q C M o s d hQ
    (fun w => K_diag_empty k _ (hz w)) (fun i => (hs' i).trans (hS i))
    (by
      intro i w hw j
      simp only [Q,family,K,Matrix.of_apply,hsupp i w hw,hz])
    (by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      exact R_variance_bound hcard hd hpsd (hs _) (fun u => g (v,u))
        (mem_filter.mp hv).2 o (hz _)) a
  have hinj : Function.Injective (@Prod.mk Bool H z) := fun _ _ h => congrArg Prod.snd h
  dsimp only [M] at hcount
  rw [card_image_of_injective _ hinj,sum_image hinj.injOn] at hcount
  let L := fun v : H => localCut (edgeForm k S a (z,v)) (fun i => g (v,i))
  have hC (v : H) : localQuad Q a (z,v) (C (z,v)) = L v := by
    simp only [C, R, localQuad_sum, L, localCut, edgeForm, Q]
  simp_rw [hC] at hcount
  have hL : (∑ v, L v) < 4*q := by
    apply (div_lt_iff₀ hq).mp
    simpa only [L,localCut,sum_div,Q,q] using hl
  have hsub : ∑ v ∈ U, L v ≤ ∑ v, L v :=
    sum_le_univ_sum_of_nonneg fun v => local_nonneg (edgeForm_nonneg hpsd hS a (z,v)) _
  have hu : (U.card : ℝ) < 5 * d + 16 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    change (U.card : ℝ) * q < (5 * d + 16) * q
    change (U.card : ℝ) * q ≤ 5 * (d : ℝ) * q + 4 * ∑ v ∈ U, L v at hcount
    linarith
  have hu' : U.card < 5*d+16 := by exact_mod_cast hu
  change U.card + 3 ≤ _
  omega

/-- The square test satisfies the cut inequality even if its value is zero. -/
theorem Wide.test_cut [DecidableEq T] (hσ : Wide (5*d+20) σ) (hb : Robust (5*d+20) σ)
    (hcard : Fintype.card I = 2*k+1) (hd : 2*(d+1) ≤ k)
    (hpsd : PSD (d+1) (tightMoment (I := I) k))
    {S : T → Finset (City H I × City H I)} (hS : ∀ i, (S i).card ≤ d) (o : T) (ho : S o = ∅)
    (y : T → ℝ) (f : City H I → Bool) (hne : ∃ u v, f u ≠ f v) :
    2 * (∑ i, ∑ j, y i * y j * moment k (link σ) (S i ∪ S j)) ≤
      (1/2 : ℝ) * ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
        ∑ i, ∑ j, y i * y j * moment k (link σ) (insert (u,v) (S i ∪ S j)) := by
  let m := moment k (link σ)
  let a := mask (link σ) S y
  let Q := family k S
  let q := quad Q a
  have hm : PSD (d+1) m := moment_psd hpsd σ
  by_cases hp : 0 < q
  · let X := fun w u v => edgeForm k S a w u v / q
    have hn (w i j) : 0 ≤ X w i j := div_nonneg (edgeForm_nonneg hpsd hS a w i j) hp.le
    have hs (w i j) : X w i j = X w j i := by
      unfold X edgeForm
      rw [E_swap]
    have hdi (w i) : X w i i = 0 := by simp [X,edgeForm,E_diag,localQuad]
    have hr (w i) : ∑ j, X w i j = 1 := by
      unfold X edgeForm
      have he (j) : (localPairs (S j) w).card ≤ d :=
        (localPairs_card_le (S j) w).trans (hS j)
      rw [← sum_div,← localQuad_sum,sum_E hcard hd he]
      exact (congrArg (· / q) (localQuad_self Q a w)).trans (div_self hp.ne')
    have h := hσ.network_lower X hn hs hdi hr
      (fun z g hc hl => hb g hc (mixed_bound hcard hd hpsd hS o ho a hp z g hl)) f hne
    have hw (u v : City H I) :
        (∑ i, ∑ j, y i * y j * moment k (link σ) (insert (u,v) (S i ∪ S j))) =
          network σ X u v * q := by
      rw [insert_eq k (link σ) hσ.separate,network,add_mul]
      change (if _ then q else 0) + (if _ then edgeForm k S a u.1 u.2 v.2 else 0) = _
      split_ifs <;> simp [X,div_mul_cancel₀ _ hp.ne']
    rw [quad_eq]
    simp_rw [hw,← sum_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hp.le
  · rw [quad_eq]
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hp))
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => psd_insert hm (u,v) T S y hS

#print axioms moment_psd
#print axioms Wide.test_cut

end ThetaFrame
