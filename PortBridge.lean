import BridgeSplit

/-!
# Single edges that meet both ports

At each label, keep one edge at each port or keep every edge. In the
cubic graph on the ports this deletes the cap part of a perfect matching.
The ordinary edge budget then pays for all the bridge restrictions.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CapRow

variable {I J : Type} [DecidableEq I] [Fintype J] {R : Equiv.Perm (I × Bool)} {k : ℕ}

/-- At one label the two ports have the same positive number of single uses. -/
def MeetsPorts (R : Equiv.Perm (I × Bool)) (A : Finset (I × Bool)) : Prop :=
  ∀ i : I, ∃ d : ℕ, 1 ≤ d ∧ ∀ b : Bool,
    (if (i,b) ∈ A then 1 else 0) + (if R.symm (i,b) ∈ A then 1 else 0) = d

variable [Fintype I]

/-- Only connectivity and the ordinary edge bound need a joint check.
The single edges need not connect all labels. -/
theorem bridge_split_of_ports (hJ : Fintype.card J = 3*k) (S F : J → Finset (I × Bool))
    (hs : ∀ j, MeetsPorts R (S j))
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (S j ∪ F j))
    (hb : ∀ p, copies S p + 2 * copies F p ≤ 2*k) :
    ∃ T u t, BridgeSplit R k S T u t := by
  classical
  have hmin (j) : ∃ A ⊆ F j, Minimal (fun U =>
      Connected (fun p => (p.1,(R p).1)) (S j ∪ U)) A := by
    exact (Set.toFinite {U | Connected (fun p : I × Bool => (p.1,(R p).1)) (S j ∪ U)}).exists_minimal_le
      (a := F j) (hc j)
  choose T hsub hj using hmin
  have he (p) : copies S p + 2 * copies T p ≤ 2*k := by
    have h : copies T p ≤ copies F p := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : p ∈ T j
      · simp [h,hsub j h]
      simp [h]
    have := hb p
    omega
  choose d hd hd' using fun j => hs j
  let u (j i) := 2 - d j i
  let t (i) := (∑ j, u j i) - 2*k
  have hpos (j) (p : I × Bool) : p ∈ S j ∨ R.symm p ∈ S j := by
    have h := hd' j p.1 p.2
    have := hd j p.1
    simp only [Prod.mk.eta] at h
    by_cases ha : p ∈ S j
    · exact .inl ha
    by_cases hh : R.symm p ∈ S j
    · exact .inr hh
    simp [ha,hh] at h
    omega
  have hprev (j p) (hp : p ∈ T j) : R.symm p ∈ S j :=
    (hpos j p).resolve_left (bridge_outside (hj j) hp)
  have hnext (j p) (hp : p ∈ T j) : R p ∈ S j :=
    (hpos j (R p)).resolve_right (by simpa using bridge_outside (hj j) hp)
  have hd2 (j) (p : I × Bool) :
      u j p.1 + (if p ∈ S j then 1 else 0) + (if R.symm p ∈ S j then 1 else 0) = 2 := by
    have h := hd' j p.1 p.2
    simp only [Prod.mk.eta] at h
    unfold u
    split_ifs at * <;> omega
  have hsum (p : I × Bool) :
      (∑ j, u j p.1) + copies S p + copies S (R.symm p) = 6*k := by
    unfold copies
    rw [← sum_add_distrib,← sum_add_distrib]
    simp only [hd2,sum_const,card_univ,hJ,smul_eq_mul]
    omega
  have hsur (p : I × Bool) :
      2*k + 2 * copies T p + 2 * copies T (R.symm p) ≤ ∑ j, u j p.1 := by
    have := hsum p
    have := he p
    have := he (R.symm p)
    omega
  refine ⟨T,u,t,hJ,hj,?_,?_,?_,he,?_,?_⟩
  · exact fun j p hp h => bridge_outside (hj j) h (hnext j p hp)
  · intro j p
    have := hd2 j p
    have h := hd j p.1
    unfold u at *
    omega
  · intro i
    have := hsur (i,false)
    dsimp only at this
    unfold t
    omega
  · intro p
    have := hsur p
    unfold t
    omega
  have room (p e : I × Bool) (i : I) (h : ∀ j, e ∈ T j → p ∈ S j) :
      2*k ≤ copies S p + 2 * copies T p + 2 * spaces S T (fun j => u j i) p e := by
    have hle : (∑ j, u j i) ≤ copies S p + copies T p + spaces S T (fun j => u j i) p e := by
      unfold copies spaces
      rw [← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hu : u j i ≤ 1 := by have := hd j i; unfold u; omega
      by_cases hp : p ∈ S j
      · rw [if_pos hp]
        omega
      by_cases ht : p ∈ T j
      · rw [if_pos ht]
        omega
      by_cases hu' : u j i = 1
      · simp [hp,ht,mt (h j) hp,hu']
      omega
    have := hsur (i,false)
    dsimp only at this
    omega
  intro p
  exact ⟨room _ _ _ (fun j h => by simpa using hnext j _ h),
    room _ _ _ (fun j h => by simpa using hprev j _ h)⟩

#print axioms bridge_split_of_ports

end RailBridge.Subdivision.Triangles
