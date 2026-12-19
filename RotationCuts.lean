import SquareCapCuts

namespace RailBridge

open Finset

noncomputable section

theorem permutation_changes {P : Type} [Fintype P]
    (a : Equiv.Perm P) (f : P → Bool) {p : P} (hp : f p ≠ f (a p)) :
    ∃ q, p ≠ q ∧ f q ≠ f (a q) := by
  classical
  let S : Finset P := Finset.univ.filter fun q ↦ f q ≠ f (a q)
  have hcard : 2 ≤ S.card := by
    have h := RailMixture.transition_two a f ⟨p, hp⟩
    have h' : (2 : ℝ) ≤ S.card := by
      simpa [S, Finset.card_filter] using h
    exact_mod_cast h'
  have hone : 1 < S.card := by omega
  obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp hone
  by_cases hpq : p ≠ q
  · exact ⟨q, hpq, (Finset.mem_filter.mp hq).2⟩
  refine ⟨r, ?_, (Finset.mem_filter.mp hr).2⟩
  intro hpr
  exact hqr ((not_ne_iff.mp hpq).symm.trans hpr)

theorem squareCaps_four_separated
    {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (hsep : ∀ p, R (R p) = p ∨ R (R (twin p)) = twin p)
    (t : I × Bool → Bool) :
    ∀ g : I × Bool → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : (I × Bool) × Bool ↦
        g j.1 ≠ g (squareCaps R t j).1).card := by
  intro g hg
  apply squareCaps_four_of_two
  by_cases hdiv : ∃ p, g (R p) ≠ g (R (R p))
  · obtain ⟨p, hp⟩ := hdiv
    obtain ⟨q, hpq, hq⟩ := permutation_changes R (fun z ↦ g (R z)) hp
    left
    by_cases hlabel : p.1 ≠ q.1
    · exact ⟨p, q, hlabel, hp, hq⟩
    have hqeq : q = twin p := by
      apply Prod.ext
      · exact (not_ne_iff.mp hlabel).symm
      · rcases p with ⟨i, b⟩
        rcases q with ⟨j, c⟩
        cases b <;> cases c <;> simp_all [twin]
    subst q
    rcases hsep p with hpair | hpair
    · refine ⟨p, R p, hR p, hp, ?_⟩
      simpa [hpair] using hp.symm
    · refine ⟨twin p, R (twin p), hR (twin p), hq, ?_⟩
      simpa [hpair] using hq.symm
  · have hgR (p : I × Bool) : g p = g (R p) := by
      simpa using Classical.not_not.mp (not_exists.mp hdiv (R.symm p))
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (triangle_cross R hR h4 g hgR hg)
    exact Or.inr ⟨hgR, i, j, hij, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩

#print axioms permutation_changes
#print axioms squareCaps_four_separated

end

end RailBridge
