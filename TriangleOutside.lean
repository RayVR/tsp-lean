import RootChoice
import TriangleAway
import TriangleDistinct
import TriangleUniformPorts

/-!
# A triangle disjoint from the root label

A nonzero label cut has a remote triangle with majority value one.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Equiv.Perm (I × Bool)} {D : Finset I}

omit [Fintype I] in
/-- On a remote triangle, `rootBit` is equal to `oddBit` for `shift`. -/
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
  have hmp : mark R D p ≠ (r, true) := fun h => hm (congrArg Prod.fst h)
  simp [rootBit, hmp]

omit [Fintype I] in
private theorem root_pair (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (r : I) (s : Fin 3) (o : I → Bool)
    {p : I × Bool} (hp : remote R r p = true) :
    (rootBit R D r s o p ≠ rootBit R D r s o (R (R p))) ↔ p.1 ∉ D := by
  have hp₂ : remote R r (R (R p)) = true := by
    rwa [remote_eq htri, remote_eq htri]
  rw [rootBit_remote hD r s o hp, rootBit_remote hD r s o hp₂]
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

private theorem near_remote
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    {r i : I} (hi : i ≠ r) :
    remote R r (i, false) = true ∨ remote R r (i, true) = true := by
  by_contra h
  push_neg at h
  have hit {b : Bool} (hb : remote R r (i, b) ≠ true) :
      ∃ q, Same R (i, b) q ∧ q.1 = r := by
    by_cases h₁ : (R (i, b)).1 = r
    · exact ⟨R (i, b), Or.inr (Or.inl rfl), h₁⟩
    · by_cases h₂ : (R (R (i, b))).1 = r
      · exact ⟨R (R (i, b)), Or.inr (Or.inr rfl), h₂⟩
      · exact False.elim (hb (by simp [remote, hi, h₁, h₂]))
  obtain ⟨p, hp, hpr⟩ := hit h.1
  obtain ⟨q, hq, hqr⟩ := hit h.2
  exact separate_ends hR htri h3 hsize i hp hq (by rw [hpr]; exact hi) (hpr.trans hqr.symm)

/-- A nonzero label cut has a remote majority triangle. -/
theorem one_outside
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    (hD : Matching R D) (r : I) (s : Fin 3) (o z : I → Bool)
    (hzr : z r = false) (hn : ∃ i, z i = true)
    (hz : ∀ p, p.1 ≠ r → (R p).1 ≠ r →
      rootBit R D r s o p = true → z p.1 = z (R p).1) :
    ∃ p, away R r z p = true := by
  have hunmarked {u : I} (hur : u ≠ r) (huD : u ∉ D) (hzu : z u = true) :
      ∃ p, away R r z p = true := by
    rcases near_remote hR htri h3 hsize hur with hu | hu
    · exact ⟨(u, false), unmarked_remote_away htri hD r s o z hz hu huD hzu⟩
    · exact ⟨(u, true), unmarked_remote_away htri hD r s o z hz hu huD hzu⟩
  obtain ⟨i, hzi⟩ := hn
  have hir : i ≠ r := fun h => by simp [h, hzr] at hzi
  by_cases hiD : i ∈ D
  · let b := shift R D r s o i
    let p : I × Bool := (i, b)
    have hb : rootBit R D r s o p = true := by
      have hm : mark R D p = p := by simp [mark, p, hiD]
      have hpr : p ≠ (r, true) := fun h => hir (congrArg Prod.fst h)
      simp [rootBit, odd_marked hD (shift R D r s o) hiD, hm, hpr, p, b]
    by_cases hrem : remote R r p = true
    · have hr : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
        simpa [remote] using hrem
      have he := hz p hr.1 hr.2.1 hb
      have hzr' : z (R p).1 = true := by rw [← he]; simpa [p] using hzi
      refine ⟨p, ?_⟩
      simp [away, hrem, majority, p, hzi, hzr']
    · have hpfirst : p.1 ≠ r := by simpa [p] using hir
      have hnearTri : (R p).1 = r ∨ (R (R p)).1 = r := by
        by_cases h₁ : (R p).1 = r
        · exact Or.inl h₁
        · right
          by_contra h₂
          have : remote R r p = true := by simp [remote, hpfirst, h₁, h₂]
          exact hrem this
      rcases matching_cases hD p with hc | hc | hc
      · rcases hnearTri with hroot | hroot
        · let u := R (R p)
          have hur : u.1 ≠ r := fun h => hR (R p) (hroot.trans h.symm)
          have hbu : rootBit R D r s o u = true := by
            simpa [u] using (root_marked_rotate_two htri hD r s o hiD).trans hb
          have hzu : z u.1 = true := by
            have he := hz u hur (by simpa [u, htri] using hir) hbu
            simpa [u, p, htri, hzi] using he
          exact hunmarked hur (by simpa [u] using hc.2.2) hzu
        · let u := R p
          have hur : u.1 ≠ r := fun h => hR (R p) (h.trans hroot.symm)
          have hzu : z u.1 = true := by
            have he := hz p hpfirst hur hb
            simpa [u, p, hzi] using he.symm
          exact hunmarked hur (by simpa [u] using hc.2.1) hzu
      · exact False.elim (hc.1 hiD)
      · exact False.elim (hc.1 hiD)
  · exact hunmarked hir hiD hzi

#print axioms rootBit_remote
#print axioms one_outside

end
end CutParityLaw.Triangles
