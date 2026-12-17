import LiftedSubtour
import Mathlib.Data.Fintype.Prod

/-!
Signed feasibility and objective value on a two-layer prism.
-/

namespace PrismSigned

open LiteralLifting LiftedSubtour

/-- Vertices of the two-layer prism on `I`. -/
abbrev P (I : Type*) := I × Bool

private theorem sum_prism_layers {I : Type*} [Fintype I] (f : P I → ℝ) (b : Bool) :
    ∑ v : P I, f v = (∑ j : I, f (j, b)) + ∑ j : I, f (j, !b) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

section RowSums

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Ordered pairs on the row and layer of `e.1`, with the diagonal pair. -/
def rowGroup (e : P I × P I) : Finset (P I × P I) :=
  Finset.univ.image (fun j : I => (e.1, (j, e.1.2)))

private theorem sum_other_layer {m : Finset (P I × P I) → ℝ} {S : Finset (P I × P I)}
    (hvert : ∀ u : P I, m (insert (u, (u.1, !u.2)) S) = m S)
    (hobl : ∀ u v : P I, u.1 ≠ v.1 → u.2 ≠ v.2 → m (insert (u, v) S) = 0)
    (u : P I) :
    ∑ j : I, m (insert (u, (j, !u.2)) S) = m S := by
  rw [Finset.sum_eq_single u.1]
  · exact hvert u
  · intro j _ hne
    exact hobl u (j, !u.2) hne.symm (by cases u.2 <;> simp)
  · intro h
    exact absurd (Finset.mem_univ u.1) h

private theorem sum_same_layer {m : Finset (P I × P I) → ℝ} {S : Finset (P I × P I)}
    (hpos : feasible (m S) (fun u v => m (insert (u, v) S)))
    (hvert : ∀ u : P I, m (insert (u, (u.1, !u.2)) S) = m S)
    (hobl : ∀ u v : P I, u.1 ≠ v.1 → u.2 ≠ v.2 → m (insert (u, v) S) = 0)
    (u : P I) :
    ∑ j : I, m (insert (u, (j, u.2)) S) = m S := by
  have hrow : ∑ v : P I, m (insert (u, v) S) = 2 * m S := hpos.row_sum u
  rw [sum_prism_layers (fun v => m (insert (u, v) S)) u.2,
    sum_other_layer hvert hobl u, two_mul] at hrow
  exact add_right_cancel hrow

/-- The sum on `rowGroup e` equals `m S`. -/
theorem sum_rowGroup {m : Finset (P I × P I) → ℝ} {S : Finset (P I × P I)}
    (hpos : feasible (m S) (fun u v => m (insert (u, v) S)))
    (hvert : ∀ u : P I, m (insert (u, (u.1, !u.2)) S) = m S)
    (hobl : ∀ u v : P I, u.1 ≠ v.1 → u.2 ≠ v.2 → m (insert (u, v) S) = 0)
    (e : P I × P I) :
    ∑ f ∈ rowGroup e, m (insert f S) = m S := by
  unfold rowGroup
  rw [Finset.sum_image]
  · exact sum_same_layer hpos hvert hobl e.1
  · intro j₁ _ j₂ _ h
    exact congrArg (fun p => p.2.1) h

end RowSums

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All signed tests of budget `d` obey `feasible`. -/
theorem feasible_eval (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hpos : ∀ S : Finset (P I × P I), S.card ≤ d →
      feasible (m S) (fun u v => m (insert (u, v) S)))
    (hvert : ∀ S : Finset (P I × P I), S.card ≤ d →
      ∀ u : P I, m (insert (u, (u.1, !u.2)) S) = m S)
    (hobl : ∀ S : Finset (P I × P I), S.card ≤ d →
      ∀ u v : P I, u.1 ≠ v.1 → u.2 ≠ v.2 → m (insert (u, v) S) = 0)
    (S : Finset (P I × P I)) (N : List (P I × P I)) (hbudget : S.card + N.length ≤ d) :
    feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N) := by
  refine LiftedSubtour.feasible_eval m d rowGroup ?_ hpos S N hbudget
  intro ⟨u, v⟩
  by_cases h2 : u.2 = v.2
  · refine Or.inr (Or.inr ⟨?_, fun T hT =>
      sum_rowGroup (hpos T hT) (hvert T hT) (hobl T hT) (u, v)⟩)
    refine Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl h2)
  · by_cases h1 : u.1 = v.1
    · left
      intro T hT
      have hv : v = (u.1, !u.2) := by
        rcases u with ⟨ui, ub⟩
        rcases v with ⟨vi, vb⟩
        cases ub <;> cases vb <;> simp_all
      rw [hv]
      exact hvert T hT u
    · exact Or.inr (Or.inl fun T hT => hobl T hT u v h1 h2)

/-- When `m ∅ = 1`, the prism objective equals `4 * Fintype.card I`. -/
theorem objective_eq (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hpos : ∀ S : Finset (P I × P I), S.card ≤ d →
      feasible (m S) (fun u v => m (insert (u, v) S)))
    (hvert : ∀ S : Finset (P I × P I), S.card ≤ d →
      ∀ u : P I, m (insert (u, (u.1, !u.2)) S) = m S)
    (hobl : ∀ S : Finset (P I × P I), S.card ≤ d →
      ∀ u v : P I, u.1 ≠ v.1 → u.2 ≠ v.2 → m (insert (u, v) S) = 0)
    (hm0 : m ∅ = 1) :
    (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
      ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} =
    4 * (Fintype.card I : ℝ) := by
  have h0 : (∅ : Finset (P I × P I)).card ≤ d := Nat.zero_le d
  have hpos0 := hpos ∅ h0
  have hvert0 := hvert ∅ h0
  have hobl0 := hobl ∅ h0
  have hinner : ∀ u : P I,
      ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} =
      (4 : ℝ) := by
    intro u
    have hlayer : ∑ v : P I, (if u.2 = v.2 then 0 else 1 : ℝ) * m {(u, v)} = 1 := by
      rw [sum_prism_layers _ u.2]
      have hsame : ∑ j : I, (if u.2 = u.2 then 0 else 1 : ℝ) * m {(u, (j, u.2))} = 0 := by
        simp
      have hdiff : ∑ j : I, (if u.2 = !u.2 then 0 else 1 : ℝ) * m {(u, (j, !u.2))} = 1 := by
        have hne : u.2 ≠ !u.2 := by cases u.2 <;> simp
        simp only [hne, ↓reduceIte, one_mul]
        simpa [hm0] using sum_other_layer hvert0 hobl0 u
      rw [hsame, hdiff, zero_add]
    have hbase : ∑ v : P I, (if u.1 = v.1 then 0 else 1 : ℝ) * m {(u, v)} = 1 := by
      rw [sum_prism_layers _ u.2]
      have hsame : ∑ j : I, (if u.1 = j then 0 else 1 : ℝ) * m {(u, (j, u.2))} = 1 := by
        have hcongr :
            ∑ j : I, (if u.1 = j then 0 else 1 : ℝ) * m {(u, (j, u.2))} =
              ∑ j : I, m (insert (u, (j, u.2)) ∅) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : u.1 = j
          · subst hj
            simp only [↓reduceIte, zero_mul]
            exact (hpos0.diag u).symm
          · simp [hj]
        rw [hcongr, sum_same_layer hpos0 hvert0 hobl0 u, hm0]
      have hdiff : ∑ j : I, (if u.1 = j then 0 else 1 : ℝ) * m {(u, (j, !u.2))} = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : u.1 = j
        · simp [hj]
        · have hzero : m {(u, (j, !u.2))} = 0 := hobl0 u (j, !u.2) hj (by cases u.2 <;> simp)
          simp [hzero]
      rw [hsame, hdiff, add_zero]
    have hsplit :
        ∑ v : P I,
          ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} =
        (∑ v : P I, (if u.2 = v.2 then 0 else 1 : ℝ) * m {(u, v)}) +
          3 * ∑ v : P I, (if u.1 = v.1 then 0 else 1 : ℝ) * m {(u, v)} := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsplit, hlayer, hbase, mul_one, ← Nat.cast_one, ← Nat.cast_ofNat (n := 3), ← Nat.cast_add]
    exact Nat.cast_ofNat
  have hsum :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} =
      ((Fintype.card I : ℝ) * 2) * 4 := by
    rw [Finset.sum_congr rfl fun u _ => hinner u]
    simp [P, Fintype.card_prod]
  rw [hsum, mul_comm (Fintype.card I : ℝ) 2, mul_assoc 2, mul_comm (Fintype.card I : ℝ) 4,
    ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]

#print axioms feasible_eval
#print axioms objective_eq

end Main

end PrismSigned
