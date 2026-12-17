import FirstClosure

/-!
# Tour validity of the first closure

Each integer price has integer tour cost.
A strict integer upper bound gives one unit of slack.
-/

namespace HalfCuts
open Finset FractionalCuts TSPRealTours CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem integer_path (c : V → V → ℤ) (a : V) (l : List V) (z : V) :
    ∃ n : ℤ, pathCost (fun u v => (c u v : ℝ)) a l z = (n : ℝ) := by
  induction l generalizing a with
  | nil => exact ⟨c a z,rfl⟩
  | cons b l ih =>
    obtain ⟨n,hn⟩ := ih b
    exact ⟨c a b + n,by simp [pathCost,hn]⟩

theorem tour_closure {r : V} {l : List V} (hn : 3 ≤ Fintype.card V) (ht : IsTour r l) :
    ∃ x, FirstClosure x ∧ ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = pathCost c r l r := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx,_,he⟩ := tour_point ht
  refine ⟨x,⟨hx,?_⟩,he⟩
  intro c B hs hu
  obtain ⟨n,hv⟩ := integer_path c r l r
  have hp := (he (fun a b => (c a b : ℝ)) (fun a b => by simp only [hs a b])).trans hv
  have h := hu x hx
  rw [hp] at h ⊢
  exact_mod_cast Int.le_sub_one_iff.mpr ((Int.cast_lt (R := ℝ)).mp h)

#print axioms tour_closure
end
end HalfCuts
