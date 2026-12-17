import ChainWeighted
import ChainSlack

/-!
One moment function satisfies the linear tests and the semidefinite tests.
The chain matrix and each cut matrix use the same involution.
-/

namespace TerminalChains
open Finset Localizing LiftedSubtour SubtourSquares

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {τ : V → V} {p d t : ℕ}

private theorem tilt_side (R : T → Finset (V × V)) (y : T → ℝ)
    (τ : V → V) (f : V → Bool) (r : ℝ) (m : Finset (V × V) → ℝ) :
    tilt R y (sideSlack τ f r m) = sideSlack τ f r (tilt R y m) := by
  funext S
  simp only [tilt,sideSlack,mul_add,sum_add_distrib,mul_sum,insert_union]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem side_slack_psd (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*(96*d+21)+12 ≤ p)
    (hpsd : PSD (97*d+22) (sideMoment τ p)) (f : V → Bool) :
    PSD d (sideSlack τ f (sideTarget τ f) (sideMoment τ p)) := by
  intro T _ R y hR
  let m := sideMoment τ p
  let r := sideTarget τ f
  let H := weighted R y m
  have he : weighted R y (sideSlack τ f r m) ∅ = sideSlack τ f r H ∅ := by
    simp only [H,weighted,tilt_side]
  simp only [weighted_eq,empty_union] at he
  rw [he,sideSlack,sub_mul,sub_add_eq_add_sub,sub_nonneg]
  exact weighted_side_bound hτ ht hV hp hpsd R y hR f

/-- At this size the same moments satisfy all subtour localizing tests. -/
theorem chain_squares (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*t+12 ≤ p)
    (htd : 4*(97*d+22)^2+5*(97*d+22) ≤ t)
    (hs : Signed t (chainMoment τ (sideMoment τ p))) :
    SubtourSOS d (chainMoment τ (sideMoment τ p)) := by
  have ht' : 96*d+21 ≤ t := by omega
  have hb : 11*((4*(97*d+22)+3)*(97*d+22)+2*(97*d+22)) ≤ p := by
    nlinarith only [hp,htd]
  have hpsd := sideMoment_psd hτ ht hV hb
  refine ⟨hs.normalized,chainMoment_psd τ (psd_mono (by omega) hpsd),?_,?_,?_,?_⟩
  · intro f hf
    exact subtourResidual_chainMoment_psd τ _ (sideMoment_tau hτ p)
      (psd_mono (by omega) hpsd) f (fun z => sideTarget τ (fun u => f (z,u)))
      (fun _ => side_slack_psd hτ ht hV (by omega) hpsd _) (target_sum ht f hf)
  · intro S hS
    exact (hs.tests S [] (by simp; omega)).symm
  · intro S hS
    exact (hs.tests S [] (by simp; omega)).diag
  · intro S hS
    exact (hs.tests S [] (by simp; omega)).row_sum

#print axioms chain_squares

end TerminalChains
