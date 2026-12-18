import TripleDual

/-!
# Integer certificates for facet bounds

An integer Farkas witness gives an exact rational lower bound on each row.
-/

namespace FacetCertificate

open Finset FractionalCuts CutObjectives HalfCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

structure WeightedShore (V : Type) [DecidableEq V] where
  set : Finset V
  weight : ℕ

structure Witness (V : Type) [DecidableEq V] where
  scale : ℕ
  cost : V → V → ℕ
  potential : V → ℕ
  shores : List (WeightedShore V)
  numerator : ℕ

structure Row (V : Type) where
  coefficient : V → V → ℕ
  rhs : ℕ
  slackNumerator : ℕ
  slackDenominator : ℕ

namespace Witness

def shore (w : Witness V) (i : Fin w.shores.length) : Finset V :=
  (w.shores.get i).set

def shoreWeight (w : Witness V) (i : Fin w.shores.length) : ℕ :=
  (w.shores.get i).weight

def penalty (w : Witness V) : ℕ :=
  ∑ i : Fin w.shores.length, w.shoreWeight i * ((w.shore i).card - 2)

def Valid (w : Witness V) : Prop :=
  0 < w.scale ∧
  (∀ i : Fin w.shores.length, large (w.shore i)) ∧
  (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    w.potential a + w.potential b + w.potential c ≤
      w.cost a b + w.cost a c + w.cost b c +
        ∑ i : Fin w.shores.length,
          if a ∈ w.shore i ∧ b ∈ w.shore i ∧ c ∈ w.shore i
          then w.shoreWeight i else 0) ∧
  3 * ∑ v, w.potential v = w.numerator + w.penalty

/-- Calculate the integer checks in one Farkas witness. -/
def check (w : Witness V) : Bool :=
  decide (0 < w.scale ∧
    (∀ i : Fin w.shores.length,
      2 ≤ (w.shore i).card ∧ 2 ≤ (w.shore i)ᶜ.card) ∧
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      w.potential a + w.potential b + w.potential c ≤
        w.cost a b + w.cost a c + w.cost b c +
          ∑ i : Fin w.shores.length,
            if a ∈ w.shore i ∧ b ∈ w.shore i ∧ c ∈ w.shore i
            then w.shoreWeight i else 0) ∧
    3 * ∑ v, w.potential v = w.numerator + w.penalty)

theorem valid_of_check {w : Witness V} (h : w.check = true) : w.Valid := by
  simpa [check, Valid, large] using h

end Witness

def Corresponds (w : Witness V) (row : Row V) : Prop :=
  0 < row.slackDenominator ∧
  (∀ a b, w.cost a b = w.scale * row.coefficient a b) ∧
  w.numerator * row.slackDenominator =
    3 * w.scale * (row.rhs * row.slackDenominator + row.slackNumerator)

/-- Calculate the exact relation between a witness and one catalog row. -/
def correspondenceCheck (w : Witness V) (row : Row V) : Bool :=
  decide (0 < row.slackDenominator ∧
    (∀ a b, w.cost a b = w.scale * row.coefficient a b) ∧
    w.numerator * row.slackDenominator =
      3 * w.scale * (row.rhs * row.slackDenominator + row.slackNumerator))

theorem corresponds_of_check {w : Witness V} {row : Row V}
    (h : correspondenceCheck w row = true) : Corresponds w row := by
  simpa [correspondenceCheck, Corresponds] using h

private theorem penalty_cast {w : Witness V} (hw : w.Valid) :
    (w.penalty : ℝ) =
      ∑ i : Fin w.shores.length,
        (w.shoreWeight i : ℝ) * ((w.shore i).card - (2 : ℝ)) := by
  unfold Witness.penalty
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul, Nat.cast_sub (hw.2.1 i).1]
  norm_num

private theorem objective_scaled (w : Witness V) (row : Row V)
    (hc : ∀ a b, w.cost a b = w.scale * row.coefficient a b)
    (x : V → V → ℝ) :
    objective (fun a b => (w.cost a b : ℝ)) x =
      w.scale * objective (fun a b => (row.coefficient a b : ℝ)) x := by
  unfold objective
  simp_rw [hc, Nat.cast_mul]
  simp only [mul_assoc, ← mul_sum]
  ring

/-- A checked integer witness proves the exact catalog row and slack. -/
theorem bound {U : V → V → V → ℝ} (hu : TripleWeights U)
    (w : Witness V) (row : Row V) (hw : w.Valid) (hc : Corresponds w row) :
    (row.rhs : ℝ) + row.slackNumerator / row.slackDenominator ≤
      objective (fun a b => (row.coefficient a b : ℝ)) (used U) := by
  have hdual := HalfCuts.triple_dual hu w.cost w.potential w.shore w.shoreWeight
    hw.2.1 hw.2.2.1
  rw [← penalty_cast hw] at hdual
  have hexact : 3 * ∑ v, (w.potential v : ℝ) = w.numerator + w.penalty := by
    exact_mod_cast hw.2.2.2
  rw [hexact] at hdual
  have hn : (w.numerator : ℝ) ≤
      3 * objective (fun a b => (w.cost a b : ℝ)) (used U) := by
    linarith
  rw [objective_scaled w row hc.2.1] at hn
  have hscale : (0 : ℝ) < w.scale := by exact_mod_cast hw.1
  have hdenominator : (0 : ℝ) < row.slackDenominator := by exact_mod_cast hc.1
  have hs : (row.rhs : ℝ) + row.slackNumerator / row.slackDenominator =
      w.numerator / (3 * w.scale) := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) hc.2.2
    norm_num only [Nat.cast_mul, Nat.cast_add] at he
    field_simp [ne_of_gt hscale, ne_of_gt hdenominator]
    nlinarith [he]
  rw [hs]
  apply (div_le_iff₀ (mul_pos (by norm_num) hscale)).2
  nlinarith

#print axioms bound

end
end FacetCertificate
