import HalfRounding
import CutObjectives

/-!
# Tour validity for half cuts
-/

namespace HalfCuts

open Finset FractionalCuts TSPRealTours SelectedCutTours TourDecomposition CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem coeff_symm (L : List (Finset V)) (h : V → ℕ) (b : ℕ) (a d : V) :
    coeff L h b a d = coeff L h b d a := by
  induction L with
  | nil => simp [coeff]; omega
  | cons S L ih =>
      simp only [coeff, List.map_cons, List.sum_cons] at ih ⊢
      have hins : inside S a d = inside S d a := by simp [inside, and_comm]
      omega

omit [Fintype V] [DecidableEq V] in
private theorem pathCost_natCast (q : V → V → ℕ) (a : V) (l : List V) (z : V) :
    ∃ n : ℕ, pathCost (fun u v => (q u v : ℝ)) a l z = (n : ℝ) := by
  induction l generalizing a with
  | nil => exact ⟨q a z, rfl⟩
  | cons v l ih =>
      obtain ⟨n, hn⟩ := ih v
      refine ⟨q a v + n, ?_⟩
      simp only [pathCost, hn, Nat.cast_add]

/-- A tour gives a feasible point that satisfies each rounded half-cut inequality. -/
theorem exists_valid {r : V} {l : List V} (hcard : 3 ≤ Fintype.card V)
    (ht : IsTour r l) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        objective c x = pathCost c r l r) ∧
      ∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ),
        (∀ S ∈ L, large S) →
          objective (fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)) x ≤
            ((rhs L h b / 2 : ℕ) : ℝ) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx, -, hobjective⟩ := tour_point ht
  refine ⟨x, hx, hobjective, ?_⟩
  intro L h b hl
  let c : V → V → ℝ := fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)
  have hbound : 2 * objective c x ≤ (rhs L h b : ℝ) := before_round hx L h b hl
  have hcsymm (a e : V) : c a e = c e a := by
    simp only [c]
    rw [coeff_symm]
  obtain ⟨n, hn⟩ := pathCost_natCast
    (fun a e => coeff L h b a e / 2) r l r
  have hinteger : objective c x = (n : ℝ) := (hobjective c hcsymm).trans hn
  have htwiceReal : ((2 * n : ℕ) : ℝ) ≤ (rhs L h b : ℝ) := by
    rw [hinteger] at hbound
    exact_mod_cast hbound
  have htwice : 2 * n ≤ rhs L h b := by exact_mod_cast htwiceReal
  have hdiv : n ≤ rhs L h b / 2 := by omega
  rw [hinteger]
  exact_mod_cast hdiv

#print axioms exists_valid

end

end HalfCuts
