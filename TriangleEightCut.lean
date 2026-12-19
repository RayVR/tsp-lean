import TriangleRemote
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
  exact unmarked_color htri hE p hp (hz p) (hz (R (R p)))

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

/-- A nonconstant cut without odd darts crosses eight or more available darts. -/
theorem eight_available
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
  have hh : 4 ≤ (univ.filter fun i =>
      (true && majority R z (i,false)) ≠ (true && majority R z (i,true))).card := by
    simpa [g,S] using hS₄
  simpa using available_charge htri (hd j) (fun _ => true) (fun _ => rfl) o z (fun p _ => hz p) hh

#print axioms eight_available

end
end CutParityLaw.Triangles
