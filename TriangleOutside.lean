import RootChoice
import TriangleAway
import TriangleUniformPorts

/-!
# Two triangles disjoint from the root label

A nonzero label cut has two distinct remote triangles with majority value one.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Equiv.Perm (I × Bool)} {D : Finset I}

omit [Fintype I] in
private theorem remote_rotate (htri : ∀ p, R (R (R p)) = p)
    {r : I} {p : I × Bool} (hp : remote R r p = true) :
    remote R r (R p) = true ∧ remote R r (R (R p)) = true := by
  simp [remote, htri] at hp ⊢
  exact ⟨⟨hp.2.1,hp.2.2,hp.1⟩, ⟨hp.2.2,hp.1,hp.2.1⟩⟩

omit [Fintype I] in
theorem rootBit_remote
    (hD : Matching R D) (r : I) (s : Fin 3) (o : I → Bool)
    {p : I × Bool} (hp : remote R r p = true) :
    rootBit R D r s o p = oddBit R D (shift R D r s o) p := by
  have hr : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
    simpa [remote] using hp
  have hm : (mark R D p).1 ≠ r := by
    rcases matching_cases hD p with h | h | h
    · simpa [mark, h.1] using hr.1
    · simpa [mark, h.1, h.2.1] using hr.2.1
    · simpa [mark, h.1, h.2.1, h.2.2] using hr.2.2
  have hmp : mark R D p ≠ (r,true) := fun h => hm (congrArg Prod.fst h)
  simp [rootBit, hmp]

omit [Fintype I] in
private theorem root_pair (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o : I → Bool)
    {p : I × Bool} (hp : remote R r p = true) :
    (rootBit R D r s o p ≠ rootBit R D r s o (R (R p))) ↔ p.1 ∉ D := by
  have hp₂ := (remote_rotate htri hp).2
  rw [rootBit_remote hD r s o hp,
    rootBit_remote hD r s o hp₂]
  exact odd_pair htri hD (shift R D r s o) p

omit [Fintype I] in
private theorem unmarked_remote_away (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o z : I → Bool)
    (hz : ∀ p, p.1 ≠ r → (R p).1 ≠ r →
      rootBit R D r s o p = true → z p.1 = z (R p).1)
    {p : I × Bool} (hp : remote R r p = true) (hu : p.1 ∉ D)
    (hzp : z p.1 = true) : away R r z p = true := by
  have hr : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
    simpa [remote] using hp
  have hpair := (root_pair htri hD r s o hp).2 hu
  by_cases hb : rootBit R D r s o p = true
  · have he := hz p hr.1 hr.2.1 hb
    have hzr : z (R p).1 = true := by rw [← he]; exact hzp
    simp [away, hp, majority, hzp, hzr]
  · have hb' : rootBit R D r s o (R (R p)) = true := by
      cases h₀ : rootBit R D r s o p <;>
        cases h₁ : rootBit R D r s o (R (R p)) <;> simp_all
    have he := hz (R (R p)) hr.2.2 (by simpa [htri] using hr.1) hb'
    rw [htri] at he
    have hzrr : z (R (R p)).1 = true := by rw [he, hzp]
    simp [away, hp, majority, hzp, hzrr]

omit [Fintype I] in
private theorem root_marked_rotate_two (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o : I → Bool)
    {p : I × Bool} (hpD : p.1 ∈ D) :
    rootBit R D r s o (R (R p)) = rootBit R D r s o p := by
  rcases matching_cases hD p with h | h | h
  · simp [rootBit, oddBit, active, mark_rotate_two htri hD,
      h.1, h.2.1, h.2.2, htri]
  · exact False.elim (h.1 hpD)
  · exact False.elim (h.1 hpD)

omit [Fintype I] in
private theorem away_rotate (htri : ∀ p, R (R (R p)) = p)
    {r : I} {z : I → Bool} {p : I × Bool} (hp : away R r z p = true) :
    away R r z (R p) = true ∧ away R r z (R (R p)) = true := by
  have hr : remote R r p = true := (Bool.and_eq_true_iff.mp hp).1
  have hm : majority R z p = true := (Bool.and_eq_true_iff.mp hp).2
  have hrem := remote_rotate htri hr
  constructor
  · simp [away, hrem.1, ← majority_rotate R z htri p, hm]
  · simp [away, hrem.2, ← majority_rotate R z htri p,
      ← majority_rotate R z htri (R p), hm]

omit [Fintype I] in
private theorem remote_majority_others (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o z : I → Bool)
    (hz : ∀ p, p.1 ≠ r → (R p).1 ≠ r →
      rootBit R D r s o p = true → z p.1 = z (R p).1)
    {p : I × Bool} (hpD : p.1 ∈ D) (hp : remote R r p = true)
    (ha : away R r z p = true) :
    z (R p).1 = true ∧ z (R (R p)).1 = true := by
  have hc := matching_cases hD p
  rcases hc with hc | hc | hc
  · have hp₁ := (remote_rotate htri hp).1
    have hp₂ := (remote_rotate htri hp).2
    have hr : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
      simpa [remote] using hp
    have hb₀ := rootBit_remote hD r s o hp
    have hb₁ := rootBit_remote hD r s o hp₁
    have hb₂ := rootBit_remote hD r s o hp₂
    have h₀ := hz p hr.1 hr.2.1
    have h₁ := hz (R p) hr.2.1 hr.2.2
    have h₂ := hz (R (R p)) hr.2.2 (by simpa [htri] using hr.1)
    have hmaj : majority R z p = true := (Bool.and_eq_true_iff.mp ha).2
    cases ha₀ : active R D (shift R D r s o) p <;>
      cases hz₀ : z p.1 <;> cases hz₁ : z (R p).1 <;>
        cases hz₂ : z (R (R p)).1 <;>
        simp [oddBit, active, mark_rotate htri hD,
          mark_rotate_two htri hD, hc.1, hc.2.1, hc.2.2, htri,
          hb₀, hb₁, hb₂, ha₀, hz₀, hz₁, hz₂, majority] at h₀ h₁ h₂ hmaj ⊢ <;>
          aesop
  · exact False.elim (hc.1 hpD)
  · exact False.elim (hc.1 hpD)

omit [Fintype I] [DecidableEq I] in
private theorem not_same_twin (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    ¬Same R p (p.1,!p.2) := by
  intro h
  have he := same_fst hR htri h rfl
  have := congrArg Prod.snd he
  cases p.2 <;> simp at this

omit [Fintype I] in
/-- A nonzero label cut has two distinct remote majority triangles. -/
theorem two_outside
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o z : I → Bool)
    (hf : ∀ p, remote R r p = true →
      remote R r (p.1,!p.2) = true ∨
        remote R r ((R p).1,!(R p).2) = true)
    (hnear : ∀ i, i ≠ r →
      remote R r (i,false) = true ∨ remote R r (i,true) = true)
    (hzr : z r = false) (hn : ∃ i, z i = true)
    (hz : ∀ p, p.1 ≠ r → (R p).1 ≠ r →
      rootBit R D r s o p = true → z p.1 = z (R p).1) :
    ∃ p q, away R r z p = true ∧ away R r z q = true ∧ ¬Same R p q := by
  have exists_away {i : I} (hir : i ≠ r) (hzi : z i = true) :
      ∃ p, away R r z p = true := by
    by_cases hiD : i ∈ D
    · let b := shift R D r s o i
      let p : I × Bool := (i,b)
      have hb : rootBit R D r s o p = true := by
        have hm : mark R D p = p := by simp [mark, p, hiD]
        have hpr : p ≠ (r,true) := fun h => hir (congrArg Prod.fst h)
        simp [rootBit, odd_marked hD (shift R D r s o) hiD, hm, hpr, p, b]
      by_cases hrem : remote R r p = true
      · have hr : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
          simpa [remote] using hrem
        have he := hz p hr.1 hr.2.1 hb
        have hzr : z (R p).1 = true := by rw [← he]; simpa [p] using hzi
        refine ⟨p, ?_⟩
        simp [away, hrem, majority, p, hzi, hzr]
      · have hpfirst : p.1 ≠ r := by simpa [p] using hir
        have hnearTri : (R p).1 = r ∨ (R (R p)).1 = r := by
          by_cases h₁ : (R p).1 = r
          · exact Or.inl h₁
          · right
            by_contra h₂
            have : remote R r p = true := by simp [remote, hpfirst, h₁, h₂]
            exact hrem this
        have hcases := matching_cases hD p
        rcases hcases with hc | hc | hc
        · have hu₁ : (R p).1 ∉ D := hc.2.1
          have hu₂ : (R (R p)).1 ∉ D := hc.2.2
          rcases hnearTri with hroot | hroot
          · let u := R (R p)
            have hur : u.1 ≠ r := by
              intro h
              exact hR (R p) (hroot.trans h.symm)
            have hbu : rootBit R D r s o u = true := by
              simpa [u] using (root_marked_rotate_two htri hD r s o hiD).trans hb
            have hzu : z u.1 = true := by
              have he := hz u hur (by simpa [u, htri] using hir) hbu
              simpa [u, p, htri, hzi] using he
            rcases hnear u.1 hur with hu | hu
            · exact ⟨(u.1,false), unmarked_remote_away htri hD r s o z hz hu
                (by simpa [u] using hu₂) hzu⟩
            · exact ⟨(u.1,true), unmarked_remote_away htri hD r s o z hz hu
                (by simpa [u] using hu₂) hzu⟩
          · let u := R p
            have hur : u.1 ≠ r := by
              intro h
              exact hR (R p) (h.trans hroot.symm)
            have hzu : z u.1 = true := by
              have he := hz p hpfirst hur hb
              simpa [u, p, hzi] using he.symm
            rcases hnear u.1 hur with hu | hu
            · exact ⟨(u.1,false), unmarked_remote_away htri hD r s o z hz hu
                (by simpa [u] using hu₁) hzu⟩
            · exact ⟨(u.1,true), unmarked_remote_away htri hD r s o z hz hu
                (by simpa [u] using hu₁) hzu⟩
        · exact False.elim (hc.1 hiD)
        · exact False.elim (hc.1 hiD)
    · rcases hnear i hir with hp | hp
      · exact ⟨(i,false), unmarked_remote_away htri hD r s o z hz hp hiD hzi⟩
      · exact ⟨(i,true), unmarked_remote_away htri hD r s o z hz hp hiD hzi⟩
  obtain ⟨i,hzi⟩ := hn
  have hir : i ≠ r := fun h => by simp [h, hzr] at hzi
  obtain ⟨p,hp⟩ := exists_away hir hzi
  have hremp : remote R r p = true := (Bool.and_eq_true_iff.mp hp).1
  let m := mark R D p
  have hmD : m.1 ∈ D := mark_mem hD p
  have hmSame : Same R p m := by
    rcases matching_cases hD p with h | h | h
    · exact Or.inl (by simp [m, mark, h.1])
    · exact Or.inr (Or.inl (by simp [m, mark, h.1, h.2.1]))
    · exact Or.inr (Or.inr (by simp [m, mark, h.1, h.2.1, h.2.2]))
  have hmAway : away R r z m = true := by
    rcases hmSame with h | h | h
    · simpa [h] using hp
    · rw [← h]
      exact (away_rotate htri hp).1
    · rw [← h]
      exact (away_rotate htri hp).2
  have hmRem : remote R r m = true := (Bool.and_eq_true_iff.mp hmAway).1
  have htrue := remote_majority_others htri hD r s o z hz hmD hmRem hmAway
  have hRmRem := (remote_rotate htri hmRem).1
  rcases hf (R m) hRmRem with hq | hq
  · let q : I × Bool := ((R m).1, !(R m).2)
    have hqAway : away R r z q = true :=
      unmarked_remote_away htri hD r s o z hz hq
        (by
          rcases matching_cases hD m with h | h | h
          · simpa [q] using h.2.1
          · exact False.elim (h.1 hmD)
          · exact False.elim (h.1 hmD)) htrue.1
    refine ⟨p,q,hp,hqAway,?_⟩
    intro hpq
    have hmq : Same R (R m) q :=
      same_trans htri (same_symm htri (Or.inr (Or.inl rfl)))
        (same_trans htri (same_symm htri hmSame) hpq)
    exact not_same_twin hR htri (R m) hmq
  · let q : I × Bool := ((R (R m)).1, !(R (R m)).2)
    have hqAway : away R r z q = true :=
      unmarked_remote_away htri hD r s o z hz hq
        (by
          rcases matching_cases hD m with h | h | h
          · simpa [q] using h.2.2
          · exact False.elim (h.1 hmD)
          · exact False.elim (h.1 hmD)) htrue.2
    refine ⟨p,q,hp,hqAway,?_⟩
    intro hpq
    have hmq : Same R (R (R m)) q :=
      same_trans htri (same_symm htri (Or.inr (Or.inr rfl)))
        (same_trans htri (same_symm htri hmSame) hpq)
    exact not_same_twin hR htri (R (R m)) hmq

#print axioms two_outside

end
end CutParityLaw.Triangles
