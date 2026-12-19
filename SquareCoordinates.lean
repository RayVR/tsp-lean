import MatchSwitch

/-!
# Square coordinates for two matchings that commute

Two disjoint matchings that commute partition a finite set into four-point orbits.
One point from each orbit gives coordinates with two boolean bits.
-/

namespace FundamentalMatch

open Finset

private def step {W : Type} (H L : W → W) (p : W) : Bool × Bool → W
  | (false, false) => p
  | (false, true) => H p
  | (true, false) => L p
  | (true, true) => H (L p)

private theorem step_H {W : Type} {H L : W → W} (hh : IsMatching H)
    (p : W) (b d : Bool) :
    H (step H L p (b, d)) = step H L p (b, !d) := by
  cases b <;> cases d
  · rfl
  · exact hh.1 p
  · rfl
  · exact hh.1 (L p)

private theorem step_L {W : Type} {H L : W → W} (hl : IsMatching L)
    (hc : Function.Commute H L) (p : W) (b d : Bool) :
    L (step H L p (b, d)) = step H L p (!b, d) := by
  cases b <;> cases d
  · rfl
  · exact (hc p).symm
  · exact hl.1 p
  · exact ((hc (L p)).symm).trans (congrArg H (hl.1 p))

private theorem step_comp {W : Type} {H L : W → W}
    (hh : IsMatching H) (hl : IsMatching L) (hc : Function.Commute H L)
    (p : W) (b₁ d₁ b₂ d₂ : Bool) :
    step H L (step H L p (b₁, d₁)) (b₂, d₂) =
      step H L p (xor b₁ b₂, xor d₁ d₂) := by
  cases b₂ <;> cases d₂
  · simp only [Bool.xor_false]
    rfl
  · simp only [Bool.xor_false, Bool.xor_true]
    exact step_H hh p b₁ d₁
  · simp only [Bool.xor_false, Bool.xor_true]
    exact step_L hl hc p b₁ d₁
  · simp only [Bool.xor_true]
    exact (congrArg H (step_L hl hc p b₁ d₁)).trans (step_H hh p (!b₁) d₁)

private theorem step_eq_self {W : Type} {H L : W → W}
    (hh : IsMatching H) (hl : IsMatching L) (hd : ∀ p, H p ≠ L p)
    {p : W} {b d : Bool} (h : step H L p (b, d) = p) :
    b = false ∧ d = false := by
  cases b <;> cases d
  · exact ⟨rfl, rfl⟩
  · exact (hh.2 p h).elim
  · exact (hl.2 p h).elim
  · exfalso
    have h' := congrArg H h
    rw [step, hh.1] at h'
    exact hd p h'.symm

private theorem step_injective {W : Type} {H L : W → W}
    (hh : IsMatching H) (hl : IsMatching L) (hd : ∀ p, H p ≠ L p)
    (hc : Function.Commute H L) (p : W) :
    Function.Injective (step H L p) := by
  rintro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ h
  have h' : step H L (step H L p (b₁, d₁)) (b₂, d₂) =
      step H L (step H L p (b₂, d₂)) (b₂, d₂) :=
    congrArg (fun q => step H L q (b₂, d₂)) h
  rw [step_comp hh hl hc, step_comp hh hl hc, Bool.xor_self, Bool.xor_self] at h'
  obtain ⟨hb, hd'⟩ := step_eq_self hh hl hd h'
  have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  have hd'' : d₁ = d₂ := by cases d₁ <;> cases d₂ <;> simp_all
  exact Prod.ext hb' hd''

private def orbit {W : Type} [DecidableEq W] (H L : W → W) (p : W) : Finset W :=
  {p, H p, L p, H (L p)}

private theorem orbit_H {W : Type} [DecidableEq W] {H L : W → W}
    (hh : IsMatching H) (hc : Function.Commute H L) (p : W) :
    orbit H L (H p) = orbit H L p := by
  ext q
  simp only [orbit, mem_insert, mem_singleton, ← hc p, hh.1 p, hh.1 (L p)]
  tauto

private theorem orbit_L {W : Type} [DecidableEq W] {H L : W → W}
    (hl : IsMatching L) (p : W) :
    orbit H L (L p) = orbit H L p := by
  ext q
  simp only [orbit, mem_insert, mem_singleton, hl.1 p]
  tauto

private theorem orbit_step {W : Type} [DecidableEq W] {H L : W → W}
    (hh : IsMatching H) (hl : IsMatching L) (hc : Function.Commute H L)
    (p : W) (x : Bool × Bool) :
    orbit H L (step H L p x) = orbit H L p := by
  rcases x with ⟨b, d⟩
  cases b <;> cases d
  · rfl
  · exact orbit_H hh hc p
  · exact orbit_L hl p
  · exact (orbit_H hh hc (L p)).trans (orbit_L hl p)

private theorem exists_step_of_mem_orbit {W : Type} [DecidableEq W]
    {H L : W → W} {p q : W} (hq : q ∈ orbit H L p) :
    ∃ x, step H L p x = q := by
  simp only [orbit, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(false, false), rfl⟩
  · exact ⟨(false, true), rfl⟩
  · exact ⟨(true, false), rfl⟩
  · exact ⟨(true, true), rfl⟩

/-- Two disjoint matchings that commute give square coordinates on a finite set. -/
theorem square_coordinates {W : Type} [Fintype W] {H L : W → W}
    (hh : IsMatching H) (hl : IsMatching L) (hd : ∀ p, H p ≠ L p)
    (hc : Function.Commute H L) :
    ∃ (I : Type) (_ : Fintype I) (v : (I × Bool × Bool) ≃ W),
      (∀ i b d, H (v (i,b,d)) = v (i,b,!d)) ∧
      (∀ i b d, L (v (i,b,d)) = v (i,!b,d)) := by
  classical
  let orbits : Finset (Finset W) := univ.image (orbit H L)
  let I : Type := {s : Finset W // s ∈ orbits}
  have hex : ∀ i : I, ∃ p : W, orbit H L p = i.1 := fun i => by
    obtain ⟨p, _, hp⟩ := mem_image.mp i.2
    exact ⟨p, hp⟩
  choose rep hrep using hex
  let f : I × Bool × Bool → W := fun x => step H L (rep x.1) x.2
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
      have horb : orbit H L (rep i₁) = orbit H L (rep i₂) := by
        simpa [f, orbit_step hh hl hc] using congrArg (orbit H L) h
      have hi : i₁ = i₂ := Subtype.ext ((hrep i₁).symm.trans (horb.trans (hrep i₂)))
      subst hi
      exact Prod.ext rfl (step_injective hh hl hd hc (rep i₁) h)
    · intro w
      let i : I := ⟨orbit H L w, mem_image.mpr ⟨w, mem_univ w, rfl⟩⟩
      have hw : w ∈ orbit H L (rep i) := by
        rw [hrep i]
        simp [i, orbit]
      obtain ⟨x, hx⟩ := exists_step_of_mem_orbit hw
      exact ⟨(i, x), hx⟩
  refine ⟨I, inferInstance, Equiv.ofBijective f hbij, ?_, ?_⟩
  · intro i b d
    exact step_H hh (rep i) b d
  · intro i b d
    exact step_L hl hc (rep i) b d

#print axioms square_coordinates

end FundamentalMatch
