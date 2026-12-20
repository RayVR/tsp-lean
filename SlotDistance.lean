import MidpointCost
import TourPairBound
import LinkBoundary
import FiberDelete
import ParityTour

/-!
# Bound on the sum of slot distances

A connected matching on the two ends of each slot gives a tour on the slots.
The tour gives an upper bound on the sum of midpoint distances between slots.
-/

namespace FundamentalMatch
open Finset

/-- A connected matching on slot ends gives an upper bound on the sum of midpoint distances. -/
theorem slot_distance_sum {K W : Type} [Fintype K] [DecidableEq K] [Nontrivial K]
    (w : K → Bool → W) (P : K × Bool → K × Bool) (hP : IsMatching P)
    (hconn : ∀ f : K → Bool, (∀ x, f (P x).1 = f x.1) → ∀ i j, f i = f j)
    (c : W → W → ℝ) (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    4 * (∑ a, ∑ b, middleDist w c a b) ≤
      (Fintype.card K : ℝ)^2 *
        ((∑ x : K × Bool, c (w x.1 x.2) (w (P x).1 (P x).2)) / 2 +
         ∑ a, c (w a false) (w a true)) := by
  classical
  obtain ⟨E, hE, m, _, hinv, hm⟩ :=
    fiber_match_edges (W := K × Bool) (F := Unit) (M := P) (pi := fun _ => ()) hP (fun _ => rfl)
  letI : Fintype E := hE
  obtain ⟨r⟩ := (inferInstance : Nonempty K)
  have heven : ∀ f : K → ZMod 2, (∑ e : E, (f (m e).1.1 + f (m e).2.1)) = 0 := by
    intro f
    have hbd := FundamentalMatch.matching_boundary hP m hm (f ∘ Prod.fst)
    have hsum : (∑ x : K × Bool, (f ∘ Prod.fst) x) = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun a _ => ?_
      simp only [Function.comp_apply, Fintype.sum_bool]
      rw [← two_mul]
      change (0 : ZMod 2) * f a = 0
      exact zero_mul (f a)
    exact hbd.trans hsum
  have hconn' : ∀ f : K → Bool, (∀ e : E, f (m e).1.1 = f (m e).2.1) → ∀ i j : K, f i = f j :=
    fun f hf => hconn f (hinv (f ∘ Prod.fst) hf)
  obtain ⟨l, hl, htour⟩ :=
    RailBridge.parity_tour r (fun e => ((m e).1.1, (m e).2.1)) heven hconn'
  have hsym := middle_symm w c cs
  have hzero := middle_zero w c
  have htri := middle_triangle w c cs cz ct
  have hpath : TSPRealTours.pathCost (middleDist w c) r l r ≤
      ∑ e : E, middleDist w c (m e).1.1 (m e).2.1 :=
    htour (middleDist w c) hsym hzero htri
  have hmid_eq : (∑ e : E, middleDist w c (m e).1.1 (m e).2.1) =
      (∑ x : K × Bool, middleDist w c x.1 (P x).1) / 2 :=
    hm (fun p q => middleDist w c p.1 q.1) (fun p q => hsym p.1 q.1)
  have hupper : (∑ x : K × Bool, middleDist w c x.1 (P x).1) ≤
      (∑ x : K × Bool, halfLink w c x.1) +
      (∑ x : K × Bool, halfLink w c (P x).1) +
      (∑ x : K × Bool, c (w x.1 x.2) (w (P x).1 (P x).2)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun x _ => middle_upper w c cs cz ct x.1 (P x).1 x.2 (P x).2
  have hPsum : (∑ x : K × Bool, halfLink w c (P x).1) = ∑ x : K × Bool, halfLink w c x.1 :=
    Equiv.sum_comp hP.1.toPerm (fun x : K × Bool => halfLink w c x.1)
  have hhalf : (∑ x : K × Bool, halfLink w c x.1) = ∑ a : K, c (w a false) (w a true) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_bool, halfLink]
    ring
  have hcost : TSPRealTours.pathCost (middleDist w c) r l r ≤
      (∑ x : K × Bool, c (w x.1 x.2) (w (P x).1 (P x).2)) / 2 +
      ∑ a, c (w a false) (w a true) := by
    linarith [hpath, hmid_eq, hupper, hPsum, hhalf]
  have hpair := pair_sum_tour (middleDist w c) hsym hzero htri r l hl
  exact hpair.trans (mul_le_mul_of_nonneg_left hcost (sq_nonneg _))

#print axioms slot_distance_sum

end FundamentalMatch
