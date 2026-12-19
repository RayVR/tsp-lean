import TriangleCoin
import TriangleThreeCut
import CubicCuts

/-!
# Available edges across a triangle cut

Four separated rail labels supply eight available crossing darts.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3 * k) → Finset I}

omit [Fintype I] in
private theorem majority_eq_of_unmarked
    (htri : ∀ p, R (R (R p)) = p)
    {E : Finset I} (hE : Matching R E)
    (o z : I → Bool)
    (hz : ∀ p, oddBit R E o p = true → z p.1 = z (R p).1)
    (p : I × Bool) (hp : p.1 ∉ E) :
    majority R z p = z p.1 := by
  have hm := hE p
  unfold Hits at hm
  have hz₀ := hz p
  have hz₁ := hz (R p)
  have hz₂ := hz (R (R p))
  by_cases h₁ : (R p).1 ∈ E
  · by_cases h₂ : (R (R p)).1 ∈ E
    · simp [hp, h₁, h₂] at hm
    · cases ho : o (R p).1 <;> cases hb : (R p).2 <;>
        cases hzp : z p.1 <;> cases hz₁p : z (R p).1 <;>
        cases hz₂p : z (R (R p)).1 <;>
        simp [oddBit, active, mark, hp, h₁, h₂, htri, ho, hb,
          hzp, hz₁p, hz₂p, majority] at hz₀ hz₁ hz₂ ⊢
  · by_cases h₂ : (R (R p)).1 ∈ E
    · cases ho : o (R (R p)).1 <;> cases hb : (R (R p)).2 <;>
        cases hzp : z p.1 <;> cases hz₁p : z (R p).1 <;>
        cases hz₂p : z (R (R p)).1 <;>
        simp [oddBit, active, mark, hp, h₁, h₂, htri, ho, hb,
          hzp, hz₁p, hz₂p, majority] at hz₀ hz₁ hz₂ ⊢
    · simp [hp, h₁, h₂] at hm

omit [Fintype I] in
private theorem majority_at_chosen_port
    (htri : ∀ p, R (R (R p)) = p)
    {E : Finset I} (hE : Matching R E)
    (o z : I → Bool)
    (hz : ∀ p, oddBit R E o p = true → z p.1 = z (R p).1)
    (i : I) : majority R z (i, o i) = z i := by
  by_cases hi : i ∈ E
  · let p : I × Bool := (i, o i)
    have hm := hE p
    unfold Hits at hm
    have h₁ : (R p).1 ∉ E := by
      intro h₁
      simp [p, hi, h₁] at hm
      omega
    have h₂ : (R (R p)).1 ∉ E := by
      intro h₂
      simp [p, hi, h₁, h₂] at hm
    have hz₀ := hz p
    have heq : z p.1 = z (R p).1 := by
      apply hz₀
      simp [oddBit, active, mark, p, hi, h₁, h₂]
    simp [majority, p, heq]
  · exact majority_eq_of_unmarked htri hE o z hz (i, o i) hi

omit [Fintype I] in
private theorem marked_difference_two
    (htri : ∀ p, R (R (R p)) = p)
    {E : Finset I} (hE : Matching R E)
    (o z : I → Bool)
    (hz : ∀ p, oddBit R E o p = true → z p.1 = z (R p).1)
    (p : I × Bool) (hp : p.1 ∈ E)
    (hdiff : majority R z p ≠ z p.1) :
    mark R E p = p ∧ mark R E (R (R p)) = p ∧
      available R E o p = true ∧ z p.1 ≠ z (R p).1 ∧
      available R E o (R (R p)) = true ∧
        z (R (R p)).1 ≠ z (R (R (R p))).1 := by
  have hm := hE p
  unfold Hits at hm
  have h₁ : (R p).1 ∉ E := by
    intro h₁
    simp [hp, h₁] at hm
    omega
  have h₂ : (R (R p)).1 ∉ E := by
    intro h₂
    simp [hp, h₁, h₂] at hm
  have hz₀ := hz p
  have hz₁ := hz (R p)
  have hz₂ := hz (R (R p))
  cases ho : o p.1 <;> cases hb : p.2 <;>
    cases hzp : z p.1 <;> cases hz₁p : z (R p).1 <;>
    cases hz₂p : z (R (R p)).1 <;>
    simp [oddBit, available, active, mark, hp, h₁, h₂, htri, ho, hb,
      hzp, hz₁p, hz₂p, majority] at hz₀ hz₁ hz₂ hdiff ⊢

/-- A nonconstant cut without odd darts crosses eight or more available darts. -/
theorem eight_available
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (j : Fin (3 * k)) (o : I → Bool) (z : I → Bool)
    (hn : PathSubtour.Nonconstant z)
    (hz : ∀ p, oddBit R (D j) o p = true → z p.1 = z (R p).1) :
    8 ≤ (univ.filter fun p =>
      available R (D j) o p = true ∧ z p.1 ≠ z (R p).1).card := by
  let g : I × Bool → Bool := fun p => majority R z p
  have hg (p : I × Bool) : g (R p) = g p :=
    (majority_rotate R z htri p).symm
  have hgn : PathSubtour.Nonconstant g := by
    obtain ⟨a,b,hab⟩ := hn
    refine ⟨(a,o a), (b,o b), ?_⟩
    rw [show g (a,o a) = z a from majority_at_chosen_port htri (hd j) o z hz a]
    rw [show g (b,o b) = z b from majority_at_chosen_port htri (hd j) o z hz b]
    exact hab
  let S := univ.filter fun i => g (i,false) ≠ g (i,true)
  have hS₃ : 3 ≤ S.card := h3 g hg hgn
  have hSD : ∀ i, g (i,false) ≠ g (i,true) → i ∈ D j := by
    intro i hi
    by_contra hiD
    have h₀ := majority_eq_of_unmarked htri (hd j) o z hz (i,false) hiD
    have h₁ := majority_eq_of_unmarked htri (hd j) o z hz (i,true) hiD
    exact hi (h₀.trans h₁.symm)
  have hS₄ : 4 ≤ S.card :=
    four_separated hd hfreq g hg hS₃ j hSD
  let side (i : I) : Bool := if g (i,false) ≠ z i then false else true
  have hside (i : I) (hi : i ∈ S) : g (i,side i) ≠ z i := by
    by_cases h₀ : g (i,false) ≠ z i
    · have hv : side i = false := if_pos h₀
      rw [hv]
      exact h₀
    · have hs := (mem_filter.mp hi).2
      have h₀' : g (i,false) = z i := not_ne_iff.mp h₀
      have h₁ : g (i,true) ≠ z i := by
        intro h
        exact hs (h₀'.trans h.symm)
      have hv : side i = true := if_neg h₀
      rw [hv]
      exact h₁
  let T := univ.filter fun p : I × Bool =>
    available R (D j) o p = true ∧ z p.1 ≠ z (R p).1
  let A := ↑S
  have hlocal (i : A) := marked_difference_two htri (hd j) o z hz
    (i.1, side i.1) (hSD i.1 (mem_filter.mp i.2).2) (hside i.1 i.2)
  let φ : A × Bool → ↑T := fun q =>
    if q.2 then
      ⟨R (R (q.1.1, side q.1.1)), by
        simp only [T, mem_filter, mem_univ, true_and]
        exact ⟨(hlocal q.1).2.2.2.2.1, (hlocal q.1).2.2.2.2.2⟩⟩
    else
      ⟨(q.1.1, side q.1.1), by
        simp only [T, mem_filter, mem_univ, true_and]
        exact ⟨(hlocal q.1).2.2.1, (hlocal q.1).2.2.2.1⟩⟩
  have hcycle (p : I × Bool) : p ≠ R (R p) := by
    intro hp
    have hrp : R p = p := (congrArg R hp).trans (htri p)
    exact hR p (congrArg Prod.fst hrp).symm
  have hφ : Function.Injective φ := by
    rintro ⟨i,a⟩ ⟨l,b⟩ hab
    have habv := congrArg Subtype.val hab
    have hmark := congrArg (fun p : I × Bool => (mark R (D j) p).1) habv
    have hil : i.1 = l.1 := by
      cases a <;> cases b <;>
        simp [φ, (hlocal i).1, (hlocal i).2.1,
          (hlocal l).1, (hlocal l).2.1] at hmark
      all_goals exact hmark
    have hi : i = l := Subtype.ext hil
    subst l
    congr 1
    cases a <;> cases b <;> simp [φ] at habv ⊢
    · exact (hcycle (i.1, side i.1) habv).elim
    · exact (hcycle (i.1, side i.1) habv.symm).elim
  have hcard := Fintype.card_le_of_injective φ hφ
  have hcard' : S.card * 2 ≤ T.card := by
    dsimp only [A] at hcard
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      Fintype.card_coe] at hcard
    simpa using hcard
  change 8 ≤ T.card
  omega

#print axioms eight_available

end
end CutParityLaw.Triangles
