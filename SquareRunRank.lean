import JoinRank
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The price of an interval of adjacent squares

Contract the odd paths and the exterior to one vertex. Each remaining
component is a piece of an even path. Two adjacent squares may use the
same path. A rank bound on the full interval charges each piece once.
-/

namespace RailBridge.Subdivision
open Finset

private def charge (a b c d : ℕ) : Fin 4 → Bool :=
  ![decide (0 < a+c ∧ 0 < a+d ∧ (a+d)%2 = 0),
    decide (0 < a+c ∧ 0 < a+b ∧ (a+b)%2 = 0),
    decide (0 < b+c ∧ (b+c)%2 = 0), decide (0 < c+d ∧ (c+d)%2 = 0)]

private theorem charge_le (a b c d : ℕ) (hy : (b+d)%2 = 1) :
    2 * (∑ j, if charge a b c d j then 1 else 0) + 1 ≤ 2 * (a+c) + b+d := by
  rw [Fin.sum_univ_four]
  simp only [charge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    decide_eq_true_eq]
  split_ifs <;> omega

/-- On odd passage the side counts pay one unit per square and two per
component other than the exterior. Here u,v,w,z are the components at
the four ports. The sides in cyclic order have counts a,b,c,d. -/
theorem square_run_rank {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (o : V) (u v w z : I → V) (a b c d : I → ℕ)
    (hy : ∀ i, (b i + d i)%2 = 1)
    (hu : ∀ i, (a i + d i)%2 = 1 → u i = o)
    (hv : ∀ i, (a i + b i)%2 = 1 → v i = o)
    (hw : ∀ i, (b i + c i)%2 = 1 → w i = o)
    (hz : ∀ i, (c i + d i)%2 = 1 → z i = o)
    (hc : ∀ f : V → Bool, (∀ i,
      (0 < a i → f (u i) = f (v i)) ∧ (0 < b i → f (v i) = f (w i)) ∧
      (0 < c i → f (w i) = f (z i)) ∧ (0 < d i → f (z i) = f (u i))) →
      ∀ x y, f x = f y) :
    2 * (Fintype.card V - 1) + Fintype.card I ≤
      ∑ i, (2 * (a i + c i) + b i + d i) := by
  classical
  let use (p : I × Fin 4) := charge (a p.1) (b p.1) (c p.1) (d p.1) p.2
  let F := univ.filter fun p => use p = true
  let g (p : I × Fin 4) : V × V :=
    let i := p.1
    ![(u i, o), (v i, o), (w i, if a i + c i = 0 then v i else o),
      (z i, if a i + c i = 0 then u i else o)] p.2
  have conn : Connected g F := by
    intro f hf
    apply hc f
    intro i
    have e (j : Fin 4) (h : charge (a i) (b i) (c i) (d i) j = true) :=
      hf (i, j) (mem_filter.mpr ⟨mem_univ _, h⟩)
    have e₀ := e 0
    have e₁ := e 1
    have e₂ := e 2
    have e₃ := e 3
    simp only [charge, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      decide_eq_true_eq, and_imp] at e₀ e₁ e₂ e₃
    by_cases h : a i + c i = 0
    · simp only [if_pos h] at e₂ e₃
      refine ⟨fun ha => by omega, ?_, fun hc => by omega, ?_⟩
      · intro hb
        by_cases h' : (b i + c i)%2 = 0
        · exact (e₂ (by omega) h').symm
        · rw [hw i (by omega), hv i (by omega)]
      · intro hd
        by_cases h' : (c i + d i)%2 = 0
        · exact e₃ (by omega) h'
        · rw [hz i (by omega), hu i (by omega)]
    · simp only [if_neg h] at e₂ e₃
      have h₀ (h' : 0 < a i + d i) : f (u i) = f o := by
        by_cases q : (a i + d i)%2 = 0
        · exact e₀ (by omega) h' q
        · rw [hu i (by omega)]
      have h₁ (h' : 0 < a i + b i) : f (v i) = f o := by
        by_cases q : (a i + b i)%2 = 0
        · exact e₁ (by omega) h' q
        · rw [hv i (by omega)]
      have h₂ (h' : 0 < b i + c i) : f (w i) = f o := by
        by_cases q : (b i + c i)%2 = 0
        · exact e₂ h' q
        · rw [hw i (by omega)]
      have h₃ (h' : 0 < c i + d i) : f (z i) = f o := by
        by_cases q : (c i + d i)%2 = 0
        · exact e₃ h' q
        · rw [hz i (by omega)]
      exact ⟨fun _ => (h₀ (by omega)).trans (h₁ (by omega)).symm,
        fun _ => (h₁ (by omega)).trans (h₂ (by omega)).symm,
        fun _ => (h₂ (by omega)).trans (h₃ (by omega)).symm,
        fun _ => (h₃ (by omega)).trans (h₀ (by omega)).symm⟩
  have lower : Fintype.card V - 1 ≤ F.card := by
    have h := connected_rank (S := ∅) (F := F) (ends := g)
      (by simpa using conn) id (by simp)
    simpa using h
  have upper := sum_le_sum (s := univ) fun i _ =>
    charge_le (a i) (b i) (c i) (d i) (hy i)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one] at upper
  apply le_trans _ upper
  dsimp only [F] at lower
  rw [card_filter, Fintype.sum_prod_type] at lower
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 lower) _

#print axioms square_run_rank

end RailBridge.Subdivision
