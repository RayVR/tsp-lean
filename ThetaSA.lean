import ThetaNetwork
import CliqueMoments
import ConditionalClique

/-!
A partial matching in each clique leaves a uniform distribution on the free endpoints.
A positive test of degree `t` can select a maximum of `t` pairs.
The remaining weights force the local color condition on each small cut.
-/

namespace ThetaFrame
open Finset OddConditioning CliqueMoments

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  {t k : ℕ} {σ : H × I → H × I}

/-- The weight of a pair in the clique after the positive test. -/
noncomputable def conditional (k : ℕ) (S : Finset (City H I × City H I)) (w : Bool × H) (i j : I) : ℝ :=
  tightMoment k (insert (i,j) (localPairs S w)) / tightMoment k (localPairs S w)

private theorem few_exceptions (hcard : Fintype.card I = 2*k+1) (ht : t < k)
    (S : Finset (City H I × City H I)) (hS : S.card ≤ t)
    (hp : ∀ w, 0 < tightMoment k (localPairs S w))
    (z : Bool) (g : H × I → Bool)
    (hl : (∑ v, localCut (conditional k S (z,v)) (fun i => g (v,i))) < 4) :
    ∃ b : H → Bool, (univ.filter fun x => g x ≠ b x.1).card ≤ 2*t+4 := by
  have hv (v : H) :
      ∃ b, ((univ.filter fun i => g (v,i) ≠ b).card : ℝ) ≤
        2 * (localPairs S (z,v)).card + localCut (conditional k S (z,v)) (fun i => g (v,i)) :=
    ConditionalClique.majority hcard (localPairs S (z,v))
      ((localPairs_card_le S (z,v)).trans hS |>.trans_lt ht) (hp _) (fun i => g (v,i))
  choose b hb using hv
  refine ⟨b,?_⟩
  have hm : (∑ v, (localPairs S (z,v)).card) ≤ t := by
    have hsum := (sum_localPairs_card S).trans hS
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at hsum
    cases z <;> omega
  have htot := sum_le_sum (s := univ) (fun v _ => hb v)
  rw [sum_add_distrib,← mul_sum] at htot
  have hc : (univ.filter fun x => g x ≠ b x.1).card =
      ∑ v, (univ.filter fun i => g (v,i) ≠ b v).card := by
    simp only [card_filter,Fintype.sum_prod_type]
  have hcast : (∑ v, ((localPairs S (z,v)).card : ℝ)) ≤ t := by exact_mod_cast hm
  have hfinal : (∑ v, ((univ.filter fun i => g (v,i) ≠ b v).card : ℝ)) ≤ 2*t+4 := by
    linarith
  rw [hc]
  exact_mod_cast hfinal

/-- A signed moment on the two parts and the three edges between them. -/
theorem Wide.signed (h : Wide (2*t+4) σ) (hcard : Fintype.card I = 2*k+1) (ht : t < k) :
    LiftedSubtour.Signed t (moment k (link σ)) := by
  apply CliqueMoments.signed hcard ht h.involutive h.separate
  intro S hS hp f hne
  let X := conditional k S
  have hloc (w) : (localPairs S w).card < k :=
    lt_of_le_of_lt ((localPairs_card_le S w).trans hS) ht
  have hn (w i j) : 0 ≤ X w i j :=
    div_nonneg (tightMoment_nonneg k _) (hp w).le
  have hs (w i j) : X w i j = X w j i := by
    unfold X conditional
    rw [tightMoment_swap]
  have hd (w i) : X w i i = 0 := by simp [X,conditional,tightMoment_loop]
  have hr (w i) : ∑ j, X w i j = 1 := by
    unfold X conditional
    rw [← sum_div,tightMoment_row hcard _ (hloc w) i,div_self (hp w).ne']
  apply h.network_lower X hn hs hd hr _ f hne
  intro z g hc hl
  obtain ⟨b,hb⟩ := few_exceptions hcard ht S hS hp z g hl
  obtain ⟨c,he⟩ := h.common_color g hc b hb
  exact ⟨c,card_image_le.trans he⟩

#print axioms Wide.signed

end ThetaFrame
