import TriangleOutside
import TriangleDistinct

/-!
# Spacing around a root label

One end of each other label has no second link to a root triangle.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [DecidableEq I]

/-- One side of each nonroot label has no second link to the root triangles. -/
def Spaced (R : Equiv.Perm (I × Bool)) (r : I) : Prop :=
  ∀ i, i ≠ r → ∃ b : Bool, ∀ (c : Bool) (p q : I × Bool),
    Same R (i,b) p → Same R (r,c) q → p.1 ≠ i → p.1 ≠ r → p.1 ≠ q.1

private theorem sameMark (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (p : I × Bool) : Same R p (mark R D p) := by
  unfold mark
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem root_same_of_not_remote {R : Equiv.Perm (I × Bool)}
    (htri : ∀ p, R (R (R p)) = p) {r : I} {p : I × Bool}
    (hpr : p.1 ≠ r) (hp : remote R r p ≠ true) :
    ∃ c : Bool, Same R (r,c) p := by
  have h : (R p).1 = r ∨ (R (R p)).1 = r := by
    by_contra hn
    push_neg at hn
    exact hp (by simp [remote, hpr, hn.1, hn.2])
  rcases h with h | h
  · refine ⟨(R p).2, ?_⟩
    have he : (r,(R p).2) = R p := Prod.ext h.symm rfl
    rw [he]
    exact same_symm htri (Or.inr (Or.inl rfl))
  · refine ⟨(R (R p)).2, ?_⟩
    have he : (r,(R (R p)).2) = R (R p) := Prod.ext h.symm rfl
    rw [he]
    exact same_symm htri (Or.inr (Or.inr rfl))

private theorem chosen_remote {R : Equiv.Perm (I × Bool)} {r i : I}
    (h : Spaced R r) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hi : i ≠ r) :
    ∃ b : Bool, remote R r (i,b) = true ∧
      ∀ p, Same R (i,b) p → p.1 ≠ i → p.1 ≠ r →
        remote R r (p.1,!p.2) = true := by
  obtain ⟨b,hb⟩ := h i hi
  let u : I × Bool := (i,b)
  have hu : remote R r u = true := by
    have h₀ : u.1 ≠ r := by simpa [u]
    have h₁ : (R u).1 ≠ r := by
      intro he
      let x := R (R u)
      have hxi : x.1 ≠ i := by
        intro hx
        apply hR x
        simpa [x, u, htri] using hx
      have hxr : x.1 ≠ r := by
        intro hx
        exact hR (R u) (he.trans hx.symm)
      have hroot : (r,(R u).2) = R u := Prod.ext he.symm rfl
      have hs : Same R (r,(R u).2) x := by
        rw [hroot]
        exact Or.inr (Or.inl rfl)
      have hc := hb (R u).2 x x (Or.inr (Or.inr rfl)) hs hxi hxr
      exact hc rfl
    have h₂ : (R (R u)).1 ≠ r := by
      intro he
      let x := R u
      have hxi : x.1 ≠ i := by
        simpa [x, u] using (hR u).symm
      have hxr : x.1 ≠ r := by
        intro hx
        exact hR x (hx.trans he.symm)
      have hroot : (r,(R (R u)).2) = R (R u) := Prod.ext he.symm rfl
      have hs : Same R (r,(R (R u)).2) x := by
        rw [hroot]
        right
        right
        change R (R (R (R u))) = R u
        exact htri (R u)
      have hc := hb (R (R u)).2 x x (Or.inr (Or.inl rfl)) hs hxi hxr
      exact hc rfl
    simp [remote, h₀, h₁, h₂]
  refine ⟨b,hu,?_⟩
  intro p hup hpi hpr
  by_cases hp : remote R r (p.1,!p.2) = true
  · exact hp
  · exfalso
    obtain ⟨c,hc⟩ := root_same_of_not_remote (p := (p.1,!p.2)) htri hpr hp
    exact (hb c p (p.1,!p.2) hup hc hpi hpr) rfl

/-- Each nonroot label has one remote triangle. -/
theorem Spaced.near {R : Equiv.Perm (I × Bool)} {r : I}
    (h : Spaced R r) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) :
    ∀ i, i ≠ r → remote R r (i,false) = true ∨ remote R r (i,true) = true := by
  intro i hi
  obtain ⟨b,hb,_⟩ := chosen_remote h hR htri hi
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

/-- A remote triangle has a remote neighbor. -/
theorem Spaced.far {R : Equiv.Perm (I × Bool)} {r : I}
    (h : Spaced R r) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) :
    ∀ p, remote R r p = true →
      remote R r (p.1,!p.2) = true ∨
        remote R r ((R p).1,!(R p).2) = true := by
  intro p hp
  have hparts : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
    simpa [remote] using hp
  have hpr : p.1 ≠ r := hparts.1
  obtain ⟨b,hb,hother⟩ := chosen_remote h hR htri hpr
  by_cases he : b = p.2
  · right
    have hs : Same R (p.1,b) (R p) := by
      rw [he]
      exact Or.inr (Or.inl rfl)
    exact hother (R p) hs (hR p).symm hparts.2.1
  · left
    have hb' : b = !p.2 := Bool.eq_not_of_ne he
    simpa [hb'] using hb

/-- The mark on the selected side differs from each root mark. -/
theorem Spaced.sep {R : Equiv.Perm (I × Bool)} {r : I}
    (h : Spaced R r) {D : Finset I} (hd : Matching R D)
    {i : I} (hi : i ≠ r) (hr : r ∉ D) (hiD : i ∉ D) :
    separate R D r i := by
  obtain ⟨b,hb⟩ := h i hi
  refine ⟨b,fun c => ?_⟩
  apply hb c (mark R D (i,b)) (mark R D (r,c))
  · exact sameMark R D (i,b)
  · exact sameMark R D (r,c)
  · intro he
    exact hiD (he.symm ▸ mark_mem hd (i,b))
  · intro he
    exact hr (he.symm ▸ mark_mem hd (i,b))

#print axioms Spaced.far
#print axioms Spaced.near
#print axioms Spaced.sep

end
end CutParityLaw.Triangles
