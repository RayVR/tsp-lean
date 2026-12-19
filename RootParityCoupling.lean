import CutParityObstruction
import MatchingCoupling

/-!
# Coupling by a root parity pattern

Two mixtures with the same pattern masses have a joint mixture.
The joint mixture pairs only equal patterns.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {Ω Δ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Δ] [DecidableEq Δ]

/-- Two mixtures with the same pattern projection have a joint law on equal patterns. -/
theorem Projects.coupling {μ : Ω → ℝ} {ν : Δ → ℝ}
    {p : Ω → Pattern} {q : Δ → Pattern} {w : Fin 4 → Bool → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hp : Projects μ p w) (hq : Projects ν q w) :
    ∃ ρ : Ω → Δ → ℝ,
      (∀ i j, 0 ≤ ρ i j) ∧
      (∀ i, ∑ j, ρ i j = μ i) ∧
      (∀ j, ∑ i, ρ i j = ν j) ∧
      ∀ i j, p i ≠ q j → ρ i j = 0 := by
  let D : Pattern → Pattern → ℝ := fun a b => if a = b then w a.1 a.2 else 0
  have hw (s : Fin 4) (b : Bool) : 0 ≤ w s b := by
    rw [← hp s b]
    exact sum_nonneg fun i _ => by
      split
      · exact hμ i
      · exact le_rfl
  have hD (a b : Pattern) : 0 ≤ D a b := by
    simp only [D]
    split
    · exact hw _ _
    · exact le_rfl
  have hrow (a : Pattern) :
      ∑ b, D a b = ∑ i, if p i = a then μ i else 0 := by
    rcases a with ⟨s, b⟩
    simp only [D]
    rw [Fintype.sum_ite_eq]
    exact (hp s b).symm
  have hcol (b : Pattern) :
      ∑ a, D a b = ∑ j, if q j = b then ν j else 0 := by
    rcases b with ⟨s, b⟩
    simp only [D]
    rw [Fintype.sum_ite_eq']
    exact (hq s b).symm
  obtain ⟨ρ, hρ, hρμ, hρν, hblock⟩ :=
    OddMatching.coupling μ ν p q D hμ hν hD hrow hcol
  refine ⟨ρ, hρ, hρμ, hρν, ?_⟩
  intro i j hij
  have hsum :
      (∑ i', ∑ j', if p i' = p i ∧ q j' = q j then ρ i' j' else 0) = 0 := by
    rw [hblock (p i) (q j)]
    simp [D, hij]
  have houter : ∀ i' ∈ (univ : Finset Ω),
      0 ≤ ∑ j', if p i' = p i ∧ q j' = q j then ρ i' j' else 0 := by
    intro i' _
    exact sum_nonneg fun j' _ => by
      split
      · exact hρ i' j'
      · exact le_rfl
  have hi := (sum_eq_zero_iff_of_nonneg houter).mp hsum i (mem_univ i)
  have hinner : ∀ j' ∈ (univ : Finset Δ),
      0 ≤ if p i = p i ∧ q j' = q j then ρ i j' else 0 := by
    intro j' _
    split
    · exact hρ i j'
    · exact le_rfl
  have hij0 := (sum_eq_zero_iff_of_nonneg hinner).mp hi j (mem_univ j)
  simpa using hij0

#print axioms Projects.coupling

end
end CutParityLaw
