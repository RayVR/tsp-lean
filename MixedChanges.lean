import OrbitChanges
import FactorCuts

/-!
# Color changes on cycles of different lengths

Each mixed cycle contributes two or more changes.
Each factor of the rail labels has an even cut.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

    (C : Equiv.Perm (E × Bool))
    (hc : ∀ i j, site i = site j ↔ C.SameCycle i j)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
include hc in
theorem site_const {A : Type} (f : E × Bool → A) {i j : E × Bool}
    (hij : site i = site j) (h : ∀ p, site p = site i → f p = f (C p)) :
    f i = f j := by
  obtain ⟨n,rfl⟩ := ((hc i j).mp hij).exists_nat_pow_eq
  clear hij
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (h _ ((hc _ _).mpr (Equiv.Perm.sameCycle_pow_left.mpr
      Equiv.Perm.SameCycle.rfl)))

include hc in
theorem mixed_changes (f : E → Bool) {d : ℕ}
    (h : d ≤ (univ.filter fun v => ∃ i j : E × Bool,
      site i = v ∧ site j = v ∧ f i.1 ≠ f j.1).card) :
    2 * d ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  let U := univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1
  refine (Nat.mul_le_mul_left 2 h).trans ?_
  rw [card_filter, mul_sum]
  have he : (∑ v, (U.filter fun p => site p = v).card) = U.card := by
    simpa using sum_card_fiberwise_eq_card_filter U univ site
  change _ ≤ U.card
  rw [← he]
  refine sum_le_sum fun v _ => ?_
  split
  next hver =>
    obtain ⟨i,j,rfl,hj,hij⟩ := hver
    let J := U.filter fun p => site p = site i
    have hpos : 0 < J.card := by
      by_contra! hn
      apply hij
      refine site_const site C hc (fun p => f p.1) hj.symm fun p hp => ?_
      by_contra hne
      have hm : p ∈ J := by simp [J,U,hp,hne]
      exact (by omega : ¬0 < J.card) (card_pos.mpr ⟨p,hm⟩)
    have hJ : J = (orbit C i).filter fun p => f (C p).1 ≠ f p.1 := by
      ext p
      simp [J,U,orbit,← hc,eq_comm, and_comm]
    have heven : Even J.card := hJ.symm ▸ even_changes C (fun p => f p.1) i
    obtain ⟨n,hn⟩ := heven
    change 2 * 1 ≤ J.card
    omega
  simp

theorem even_side_cut (P : Finset (E × Bool)) (D : Finset E) (f : E → Bool)
    (hp : ∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) :
    Even (P.filter fun j => f j.1 ≠ f (C j).1).card := by
  let z (j : E × Bool) : ZMod 2 := if f j.1 then 1 else 0
  have h := factor_parity C P D hp z
  have hz (i : E) : z (i,false) + z (i,true) = 0 :=
    (show ∀ x : ZMod 2, x + x = 0 by decide) _
  have he (j : E × Bool) :
      z j + z (C j) = if f j.1 ≠ f (C j).1 then 1 else 0 := by
    unfold z
    cases f j.1 <;> cases f (C j).1 <;> decide
  simp only [he, hz, sum_const_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.eq_zero_iff_even.mp h

#print axioms mixed_changes
#print axioms even_side_cut

end CyclePorts
