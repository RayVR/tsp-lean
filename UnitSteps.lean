import GridDistance

/-!
# Unit distances in the maximum norm

A bound on the differences of an integer function at unit distance
gives the distance bound on all pairs. A shortest path stays in
the coordinate box of its endpoints.
-/

namespace RailBridge.Layers
open Finset

variable {A : Type} [Fintype A]

theorem box_self {V : Type} (u : V → A → ℕ) (i : V) : boxDist u i i = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ => (Nat.dist_self (u i a)).le)

/-- Move one step on each axis that has not reached its endpoint. -/
private theorem unit_step (x y : A → ℕ) {n : ℕ} (hd : boxDist id x y ≤ n + 1) :
    ∃ z, boxDist id x z ≤ 1 ∧ boxDist id z y ≤ n := by
  let z (a : A) := if x a < y a then x a + 1 else if y a < x a then x a - 1 else x a
  refine ⟨z,Finset.sup_le fun a _ => ?_,Finset.sup_le fun a _ => ?_⟩
  · simp only [id,Nat.dist,z]
    split_ifs <;> omega
  · have ha := (box_coord id x y a).trans hd
    simp only [id,Nat.dist,z] at ha ⊢
    split_ifs <;> omega

/-- Unit steps suffice. The hypothesis applies to ordered pairs. -/
theorem unit_lipschitz (F : (A → ℕ) → ℤ)
    (hu : ∀ x y, boxDist id x y = 1 → F x ≤ F y + 1) (x y : A → ℕ) :
    F x ≤ F y + boxDist id x y := by
  have hz (u v : A → ℕ) (h : boxDist id u v = 0) : u = v := by
    funext a
    have ha := box_coord id u v a
    simp only [id,Nat.dist] at ha
    omega
  suffices ∀ n : ℕ, boxDist id x y ≤ n → F x ≤ F y + n from this _ le_rfl
  intro n
  induction n generalizing x with
  | zero =>
    intro h
    rw [hz _ _ (Nat.eq_zero_of_le_zero h)]
    simp
  | succ n ih =>
    intro h
    obtain ⟨z,hxz,hzy⟩ := unit_step x y h
    have h₁ : F x ≤ F z + 1 := by
      by_cases he : boxDist id x z = 0
      · rw [hz _ _ he]
        omega
      exact hu x z (by omega)
    have h₂ := ih z hzy
    omega

#print axioms unit_lipschitz

end RailBridge.Layers
