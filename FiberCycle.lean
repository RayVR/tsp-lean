import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Fin.Basic

/-!
Each map between finite types has a permutation that holds the map value constant.
A `Bool` function that is constant on each step of this permutation is constant on each fiber.
-/

namespace DirectedGap

/-- Cyclic addition of `1` on `Fin n`, or the identity when `n = 0`. -/
private def finCycle : (n : ℕ) → Equiv.Perm (Fin n)
  | 0 => Equiv.refl (Fin 0)
  | n + 1 => Equiv.addRight (1 : Fin (n + 1))

private lemma finCycle_const {n : ℕ} {g : Fin n → Bool}
    (hg : ∀ i, g (finCycle n i) = g i) (i j : Fin n) : g i = g j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hnat : ∀ k : ℕ, g (k : Fin (m + 1)) = g 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (hg (k : Fin (m + 1))).trans ih
    have hi : g i = g 0 := by
      simpa [Fin.cast_val_eq_self] using hnat i.val
    have hj : g j = g 0 := by
      simpa [Fin.cast_val_eq_self] using hnat j.val
    exact hi.trans hj.symm

/--
Each map between finite types has a permutation that keeps map values equal.
A `Bool` function that is constant on each step of this permutation is constant on each fiber.
-/
theorem exists_fiber_cycle {E V : Type} [Fintype E] [Fintype V] (s : E → V) :
    ∃ σ : Equiv.Perm E,
      (∀ e, s (σ e) = s e) ∧
      ∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, s e = s f → x e = x f := by
  classical
  let φ : (v : V) → {e : E // s e = v} ≃ Fin (Fintype.card {e : E // s e = v}) :=
    fun v => Fintype.equivFin {e : E // s e = v}
  let τ : (v : V) → Equiv.Perm {e : E // s e = v} :=
    fun v => (φ v).symm.permCongr (finCycle (Fintype.card {e : E // s e = v}))
  let σ : Equiv.Perm E :=
    (Equiv.sigmaFiberEquiv s).permCongr (Equiv.sigmaCongrRight τ)
  have hσ : ∀ v (a : {e : E // s e = v}), σ a.1 = (τ v a).1 := by
    rintro _ ⟨a, rfl⟩
    rfl
  refine ⟨σ, ?_, ?_⟩
  · intro e
    have he := hσ (s e) ⟨e, rfl⟩
    rw [he]
    exact (τ (s e) ⟨e, rfl⟩).2
  · intro x hx e f hef
    let v : V := s e
    let g : Fin (Fintype.card {a : E // s a = v}) → Bool :=
      fun i => x ((φ v).symm i).1
    have hg : ∀ i, g (finCycle (Fintype.card {a : E // s a = v}) i) = g i := by
      intro i
      change x ((φ v).symm (finCycle (Fintype.card {a : E // s a = v}) i)).1 =
        x ((φ v).symm i).1
      have hτ :
          (τ v ((φ v).symm i)).1 =
            ((φ v).symm (finCycle (Fintype.card {a : E // s a = v}) i)).1 := by
        simp [τ]
      rw [← hτ, ← hσ v ((φ v).symm i)]
      exact hx ((φ v).symm i).1
    have hconst := finCycle_const hg (φ v ⟨e, rfl⟩) (φ v ⟨f, hef.symm⟩)
    simpa [g] using hconst

#print axioms exists_fiber_cycle

end DirectedGap
