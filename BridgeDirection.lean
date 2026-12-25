import BridgeFill
import BridgeTotals

/-!
# One direction of the two tour lists

First count the direct edges and shortcuts. The balance equation at a port
and the bridge counts determine both totals. The step cost of the bridges
then cancels at each end.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n k : ℕ}
    {R : Equiv.Perm (I × Bool)}

omit [Fintype I] in
private theorem bridge_counts (d : J → CapRow R) (T : J → Finset (I × Bool))
    (D : I × Bool → ℕ) (p : I × Bool) (t q : ℕ)
    (hu : ∑ j, (d j).u p.1 = 6*k + 6*t)
    (hq : q + D p = t + D (R.symm p))
    (hsep : ∀ j, ∀ e ∈ T j, R e ∉ T j)
    (hD : ∀ e, copies T e = 3*D e)
    (hb : ∀ e, (∑ j, ((d j).x e + (d j).y e)) + 2 * copies T e = 6*k) :
    (∑ j, (d j).x p) = 3*k + 3*q ∧
    (∑ j, (d j).y p) + 3*q + 6*D p = 3*k ∧
    (∑ j, ((d j).y p + if p ∈ ends R (T j) then 1 else 0)) + 3*t = 3*k := by
  have he : (∑ j, if p ∈ ends R (T j) then 1 else 0) =
      copies T p + copies T (R.symm p) := by
    unfold copies
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : R.symm p ∈ T j
    · have hn : p ∉ T j := by simpa using hsep j _ h
      simp [h,hn]
    simp [h]
  have hbal := sum_congr (s₁ := univ) rfl fun j _ => (d j).balance p
  rw [sum_add_distrib,sum_add_distrib (f := fun j => (d j).u p.1),hu] at hbal
  have h := hb p
  have h' := hb (R.symm p)
  rw [sum_add_distrib,hD] at h
  rw [hD] at h'
  rw [sum_add_distrib,he,hD,hD]
  omega

/-- Prices in one direction differ from the projection by two explicit sums.
The opposite direction reverses the sign of each sum. -/
theorem direction (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (hJ : Fintype.card J = 9*k) (S T : J → Finset (I × Bool)) (u : J → I → ℕ)
    (t : I → ℕ) (D q : I × Bool → ℕ)
    (hjoin : ∀ j, Minimal (fun U => Connected (fun p => (p.1,(R p).1)) (S j ∪ U)) (T j))
    (hsep : ∀ j, ∀ p ∈ T j, R p ∉ T j)
    (hu : ∀ j i, u j i ≤ 1)
    (hs : ∀ j p, u j p.1 =
      ((if p ∈ S j then 1 else 0) + if R.symm p ∈ S j then 1 else 0) % 2)
    (ht : ∀ i, ∑ j, u j i = 6*k + 6*t i)
    (hD : ∀ p, copies T p = 3*D p)
    (hq : ∀ p, q p + D p = t p.1 + D (R.symm p))
    (hq' : ∀ p, q p ≤ 2*t p.1)
    (he : ∀ p, Even (copies S p))
    (hb : ∀ p, copies S p + 2 * copies T p ≤ 6*k)
    (ha : ∀ p, 6*k ≤ copies S p + 2 * copies T p +
      2 * spaces S T (fun j => u j (R p).1) p (R.symm p)) :
    ∃ l : J → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ v w, c v w = c w v) → (∑ j, pathCost c r (l j) r) =
        3 * k * ((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) +
        (∑ i, offset R c i (t i) (fun b => q (i,b))) + excess R D c := by
  obtain ⟨d,hd,hs',hend,hb'⟩ := bridge_rows S T u hjoin hu hs he hb ha
  have hquota (i) : (∑ j, (d j).u i) = 6*k + 6*t i := by simp only [hd,ht]
  have hle (i) : 2*t i ≤ k := by
    have h := sum_le_sum (s := univ) fun j _ => hu j i
    rw [ht,sum_const,card_univ,hJ,smul_eq_mul] at h
    omega
  have hcount (p) := bridge_counts d T D p (t p.1) (q p) (hquota p.1)
    (hq p) hsep hD hb'
  obtain ⟨l,hl,hc⟩ := bridge_mixture hn hR r d T t q
    (fun j => by simp only [hs']; exact hjoin j) hend hsep hquota hle hq'
    (fun p => (hcount p).1) (fun p => (hcount p).2.2)
  refine ⟨l,hl,fun c hsym => ?_⟩
  have hp (i) := path_total hJ d D i (t i) (fun b => q (i,b)) (hquota i)
    (fun b => hq (i,b)) (fun b => (hcount (i,b)).1) (fun b => (hcount (i,b)).2.1) c hsym
  rw [hc c hsym,← bridge_sum R D c hsym]
  simp only [hp,hD,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Fintype.sum_prod_type]
  conv_rhs => rw [mul_add,mul_sum,mul_sum,Fintype.sum_prod_type]
  ring

#print axioms direction

end RailBridge.Subdivision.Triangles.CapRow
