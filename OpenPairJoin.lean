import OpenPairCore

/-!
# Open root label

Each label has two ports.
If the root is not in `D`, parity makes the two root ports equal.
If the root is in `D`, for each color, one root port has no edges of that color.
The set `K` connects that port to the other labels.
-/

namespace RailBridge.TwoPort
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {r : I}
  {D : Finset I} {S H : Finset (I × Bool)}

private theorem parity_compl
    (hp : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1) (p : I × Bool) :
    (portDegree R Sᶜ p : ZMod 2) = if p.1 ∈ D then 0 else 1 := by
  have hsum : portDegree R Sᶜ p + portDegree R S p = 2 := by
    simp only [portDegree, mem_compl]
    split_ifs <;> omega
  have hz : (portDegree R Sᶜ p : ZMod 2) + (portDegree R S p : ZMod 2) = 0 := by
    rw [← Nat.cast_add, hsum, ZMod.natCast_self]
  have hcancel : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact (hcancel _ _ hz).trans (hp p)

private theorem root_eq_of_not_mem
    (hp : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1)
    (hrD : r ∉ D) (z : I × Bool → Bool)
    (hz : ∀ i, i ≠ r → z (i, false) = z (i, true))
    (hS : ∀ p ∈ S, z p = z (R p)) :
    z (r, false) = z (r, true) := by
  let f : I × Bool → ZMod 2 := fun p => if z p then 1 else 0
  have hzero : ∀ a : ZMod 2, a + a = 0 := by decide
  have hpar := RailBridge.factor_parity R S D hp f
  have hlhs : (∑ p ∈ S, (f p + f (R p))) = 0 :=
    sum_eq_zero fun p hpS => by simp only [f, hS p hpS, hzero]
  have hrhs : (∑ i ∈ Dᶜ, (f (i, false) + f (i, true))) = f (r, false) + f (r, true) := by
    apply sum_eq_single_of_mem r (mem_compl.mpr hrD)
    intro i _ hir
    simp only [f, hz i hir, hzero]
  have hsum : f (r, false) + f (r, true) = 0 := hrhs.symm.trans (hpar.symm.trans hlhs)
  have hbool : ∀ a b : Bool,
      ((if a then 1 else 0) + (if b then 1 else 0) : ZMod 2) = 0 → a = b := by decide
  exact hbool _ _ hsum

private theorem empty_root_port (hR : ∀ p, p.1 ≠ (R p).1)
    (hp : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1)
    (hb : Connected (fun p => (p.1, (R p).1)) (Sᶜ ∪ H))
    (hh : ∀ p ∈ H, p.1 ≠ r ∧ (R p).1 ≠ r) (hrD : r ∈ D) :
    ∃ t : Bool, (r, t) ∉ S ∧ R.symm (r, t) ∉ S := by
  have hex : ∃ p ∈ Sᶜ ∪ H, decide (p.1 = r) ≠ decide ((R p).1 = r) := by
    by_contra hall
    push_neg at hall
    have hconst := hb (fun i => decide (i = r)) hall r (R (r, false)).1
    have hne : r ≠ (R (r, false)).1 := hR (r, false)
    simp [hne.symm] at hconst
  obtain ⟨p, hpSH, hdiff⟩ := hex
  have hpS : p ∈ Sᶜ := by
    rcases mem_union.mp hpSH with h | h
    · exact h
    · exfalso
      obtain ⟨h1, h2⟩ := hh p h
      simp [h1, h2] at hdiff
  have ht : ∃ t : Bool, (r, t) ∉ S ∨ R.symm (r, t) ∉ S := by
    by_cases h1 : p.1 = r
    · refine ⟨p.2, Or.inl ?_⟩
      have heq : (r, p.2) = p := Prod.ext h1.symm rfl
      simpa [heq] using mem_compl.mp hpS
    · have h2 : (R p).1 = r := by
        by_contra h2
        simp [h1, h2] at hdiff
      refine ⟨(R p).2, Or.inr ?_⟩
      have heq : (r, (R p).2) = R p := Prod.ext h2.symm rfl
      simpa [heq] using mem_compl.mp hpS
  obtain ⟨t, hmiss⟩ := ht
  refine ⟨t, ?_⟩
  have heven : (portDegree R S (r, t) : ZMod 2) = 0 := by simpa [hrD] using hp (r, t)
  simp only [portDegree] at heven
  by_cases h1 : (r, t) ∈ S <;> by_cases h2 : R.symm (r, t) ∈ S
  · rcases hmiss with h | h <;> contradiction
  · simp [h1, h2] at heven
  · simp [h1, h2] at heven
  · exact ⟨h1, h2⟩

private theorem joins_side (hR : ∀ p, p.1 ≠ (R p).1)
    (hp : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1)
    (hr : Connected (fun p => (p.1, (R p).1)) (S ∪ H))
    (hb : Connected (fun p => (p.1, (R p).1)) (Sᶜ ∪ H))
    (hh : ∀ p ∈ H, p.1 ≠ r ∧ (R p).1 ≠ r)
    (K : Finset (I × Bool)) (hk : r ∈ D → ∀ t : Bool, (r, t) ∈ K ∨ R.symm (r, t) ∈ K) :
    Joins R r (S ∪ (H ∪ K)) := by
  intro z hz hP
  by_cases hrD : r ∈ D
  · obtain ⟨t, h1, h2⟩ := empty_root_port hR hp hb hh hrD
    let g : I → Bool := fun i => if i = r then z (r, !t) else z (i, false)
    have hzg (q : I × Bool) (hq : q ≠ (r, t)) : z q = g q.1 := by
      rcases q with ⟨i, b⟩
      by_cases hi : i = r
      · subst hi
        have hbt : b = !t := by cases b <;> cases t <;> simp_all
        simp [g, hbt]
      · cases b
        · simp [g, hi]
        · simp [g, hi, (hz i hi).symm]
    have hconst : ∀ i j, g i = g j := by
      apply hr g
      intro p hpSH
      have hne1 : p ≠ (r, t) := by
        rcases mem_union.mp hpSH with h | h
        · exact fun heq => h1 (heq ▸ h)
        · exact fun heq => (hh p h).1 (congrArg Prod.fst heq)
      have hne2 : R p ≠ (r, t) := by
        rcases mem_union.mp hpSH with h | h
        · exact fun heq => h2 (by simpa [← heq] using h)
        · exact fun heq => (hh p h).2 (congrArg Prod.fst heq)
      rw [← hzg p hne1, ← hzg (R p) hne2]
      exact hP p (by
        rcases mem_union.mp hpSH with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_left _ h))
    have hall_ne (q : I × Bool) (hq : q ≠ (r, t)) : z q = g r :=
      (hzg q hq).trans (hconst q.1 r)
    have hlast : z (r, t) = g r := by
      rcases hk hrD t with hK | hK
      · have hne : R (r, t) ≠ (r, t) := fun heq =>
          hR (r, t) (congrArg Prod.fst heq).symm
        exact (hP (r, t) (mem_union_right _ (mem_union_right _ hK))).trans
          (hall_ne (R (r, t)) hne)
      · have hne : R.symm (r, t) ≠ (r, t) := fun heq => by
          have h := hR (R.symm (r, t))
          rw [Equiv.apply_symm_apply, heq] at h
          exact h rfl
        have hstep := hP (R.symm (r, t)) (mem_union_right _ (mem_union_right _ hK))
        simp only [Equiv.apply_symm_apply] at hstep
        exact hstep.symm.trans (hall_ne (R.symm (r, t)) hne)
    have hall (q : I × Bool) : z q = g r := by
      by_cases hq : q = (r, t)
      · exact hq ▸ hlast
      · exact hall_ne q hq
    intro p q
    exact (hall p).trans (hall q).symm
  · have hroot : z (r, false) = z (r, true) :=
      root_eq_of_not_mem hp hrD z hz fun p hpS => hP p (mem_union_left _ hpS)
    have hzg (q : I × Bool) : z q = z (q.1, false) := by
      rcases q with ⟨i, b⟩
      cases b
      · rfl
      · by_cases hi : i = r
        · exact hi ▸ hroot.symm
        · exact (hz i hi).symm
    have hconst : ∀ i j, z (i, false) = z (j, false) := by
      apply hr (fun i => z (i, false))
      intro p hpSH
      rw [← hzg p, ← hzg (R p)]
      exact hP p (by
        rcases mem_union.mp hpSH with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_left _ h))
    intro p q
    rw [hzg p, hzg q]
    exact hconst p.1 q.1

/-- Each color connects all ports after the split of the root. -/
theorem open_root (hR : ∀ p, p.1 ≠ (R p).1)
    (hp : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1)
    (hr : Connected (fun p => (p.1,(R p).1)) (S ∪ H))
    (hb : Connected (fun p => (p.1,(R p).1)) (Sᶜ ∪ H))
    (hh : ∀ p ∈ H, p.1 ≠ r ∧ (R p).1 ≠ r)
    (K : Finset (I × Bool)) (hk : r ∈ D → ∀ t : Bool, (r,t) ∈ K ∨ R.symm (r,t) ∈ K) :
    OpenPair R r D S (H ∪ K) where
  parity := hp
  red := joins_side hR hp hr hb hh K hk
  blue := joins_side hR (parity_compl hp) hb (by simpa [compl_compl] using hr) hh K hk

#print axioms open_root

end RailBridge.TwoPort
