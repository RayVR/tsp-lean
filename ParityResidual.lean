import ThresholdGap
import TightShore

/-!
# A parity residual reduction

Endpoint prices split an integer cost into a cut term and a nonnegative residual.
Mixed parity gives a tight cut on a fractional Hamiltonian cycle of residual cost zero.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices with odd endpoint price. -/
def oddPriceSet (p : V → ℕ) : Finset V :=
  Finset.univ.filter fun i => Odd (p i)

/-- The residual after endpoint prices and their parity cut are removed. -/
def parityResidual (C : V → V → ℕ) (p : V → ℕ) (i j : V) : ℕ :=
  (2 * C i j - (p i + p j)) / 2

private theorem parityResidual_point (C : V → V → ℕ) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j) (i j : V) :
    2 * C i j = p i + p j + delta (oddPriceSet p) i j +
      2 * parityResidual C p i j := by
  let d : ℕ := if p i % 2 = p j % 2 then 0 else 1
  have hi : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
  have hj : p j % 2 = 0 ∨ p j % 2 = 1 := by omega
  have hnat : 2 * C i j = p i + p j + d + 2 * parityResidual C p i j := by
    unfold d parityResidual
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      simp only [hi, hj, Nat.zero_ne_one, Nat.one_ne_zero, if_true, if_false]
    all_goals
      have hiDiv := Nat.mod_add_div (p i) 2
      have hjDiv := Nat.mod_add_div (p j) 2
      have hrDiv := Nat.mod_add_div (2 * C i j - (p i + p j)) 2
      have hsub : p i + p j + (2 * C i j - (p i + p j)) = 2 * C i j :=
        Nat.add_sub_of_le (hle i j)
      omega
  have hd : (d : ℝ) = delta (oddPriceSet p) i j := by
    unfold d oddPriceSet delta
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
    have hi : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
    have hj : p j % 2 = 0 ∨ p j % 2 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]
  have hcast : ((2 * C i j : ℕ) : ℝ) =
      ((p i + p j + d + 2 * parityResidual C p i j : ℕ) : ℝ) := by
    exact_mod_cast hnat
  norm_num [Nat.cast_add, Nat.cast_mul] at hcast
  rw [hd] at hcast
  exact hcast

/-- The cost of a subtour point has three terms. -/
theorem SubtourFeasible.parity_residual_value {x : V → V → ℝ}
    (hx : SubtourFeasible x) (C : V → V → ℕ) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j) :
    objective (fun i j => (C i j : ℝ)) x =
      (∑ i, (p i : ℝ)) + cutWeight x (oddPriceSet p) / 2 +
        objective (fun i j => (parityResidual C p i j : ℝ)) x := by
  have hpoint (i j : V) : (C i j : ℝ) =
      ((p i + p j : ℕ) : ℝ) / 2 + delta (oddPriceSet p) i j / 2 +
        (parityResidual C p i j : ℝ) := by
    have h := parityResidual_point C p hle i j
    have hcast : ((2 * C i j : ℕ) : ℝ) =
        ((p i + p j : ℕ) : ℝ) + delta (oddPriceSet p) i j +
          ((2 * parityResidual C p i j : ℕ) : ℝ) := by
      exact_mod_cast h
    norm_num [Nat.cast_add, Nat.cast_mul] at hcast
    rw [Nat.cast_add]
    linarith
  have hfun : (fun i j => (C i j : ℝ)) = fun i j =>
      ((p i + p j : ℕ) : ℝ) / 2 + delta (oddPriceSet p) i j / 2 +
        (parityResidual C p i j : ℝ) := by
    funext i j
    exact hpoint i j
  rw [hfun, objective_add, objective_add]
  have hends : objective (fun i j => ((p i + p j : ℕ) : ℝ) / 2) x =
      ∑ i, (p i : ℝ) := by
    calc
      _ = objective (fun i j => (1 / 2 : ℝ) * ((p i + p j : ℕ) : ℝ)) x := by
        congr 1
        funext i j
        ring
      _ = (1 / 2 : ℝ) * objective (fun i j => ((p i + p j : ℕ) : ℝ)) x :=
        objective_mul x _ _
      _ = _ := by rw [objective_ends hx p]; ring
  have hcut : objective (fun i j => delta (oddPriceSet p) i j / 2) x =
      cutWeight x (oddPriceSet p) / 2 := by
    calc
      _ = objective (fun i j => (1 / 2 : ℝ) * delta (oddPriceSet p) i j) x := by
        congr 1
        funext i j
        ring
      _ = (1 / 2 : ℝ) * objective (delta (oddPriceSet p)) x := objective_mul x _ _
      _ = _ := by rw [objective_delta hx.symm]; ring
  rw [hends, hcut]

omit [DecidableEq V] in
private theorem oddPriceSet_proper (p : V → ℕ)
    (hmix : ∃ i j, p i % 2 ≠ p j % 2) :
    (oddPriceSet p).Nonempty ∧ oddPriceSet p ≠ Finset.univ := by
  obtain ⟨i, j, hij⟩ := hmix
  have hi : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
  have hj : p j % 2 = 0 ∨ p j % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (hij (hi.trans hj.symm)).elim
  · refine ⟨⟨j, by simp [oddPriceSet, Nat.odd_iff, hj]⟩, ?_⟩
    intro h
    have : i ∈ oddPriceSet p := h.symm ▸ Finset.mem_univ i
    simp [oddPriceSet, Nat.odd_iff, hi] at this
  · refine ⟨⟨i, by simp [oddPriceSet, Nat.odd_iff, hi]⟩, ?_⟩
    intro h
    have : j ∈ oddPriceSet p := h.symm ▸ Finset.mem_univ j
    simp [oddPriceSet, Nat.odd_iff, hj] at this
  · exact (hij (hi.trans hj.symm)).elim

/-- Mixed parity gives a fractional Hamiltonian cycle of cost one
above the sum of the prices. Its parity cut is tight. -/
theorem TripleWeights.mixed_parity_residual {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (C : V → V → ℕ) (hs : ∀ i j, C i j = C j i) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j)
    (hcost : objective (fun i j => (C i j : ℝ)) (used U) <
      (∑ i, (p i : ℝ)) + 2)
    (hmix : ∃ i j, p i % 2 ≠ p j % 2) :
    ∃ x, SubtourFeasible x ∧ cutWeight x (oddPriceSet p) = 2 ∧
      objective (fun i j => (parityResidual C p i j : ℝ)) x = 0 ∧
      (∀ i j, 0 < parityResidual C p i j → x i j = 0) ∧
      objective (fun i j => (C i j : ℝ)) x = (∑ i, (p i : ℝ)) + 1 := by
  have hproper := oddPriceSet_proper p hmix
  have hvalue := HalfCuts.SubtourFeasible.parity_residual_value hu.feasible C p hle
  have hfs (i j : V) : parityResidual C p i j = parityResidual C p j i := by
    unfold parityResidual
    rw [hs,add_comm (p i)]
  obtain ⟨x,hx,hcut,hz,hsupp⟩ := HalfCuts.TripleWeights.tight_shore hu hn _ hfs (oddPriceSet p)
    hproper.1 hproper.2 (by linarith)
  refine ⟨x,hx,hcut,hz,hsupp,?_⟩
  rw [HalfCuts.SubtourFeasible.parity_residual_value hx C p hle,hcut,hz]
  ring

/-- With a gap of one, all admissible prices two below the target share one parity. -/
theorem TripleWeights.common_parity_residual {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (C : V → V → ℕ) (hs : ∀ i j, C i j = C j i) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j)
    (hcost : objective (fun i j => (C i j : ℝ)) (used U) <
      (∑ i, (p i : ℝ)) + 2)
    (hlow : ∀ x, SubtourFeasible x →
      (∑ i, (p i : ℝ)) + 1 < objective (fun i j => (C i j : ℝ)) x) :
    (∀ i j, p i % 2 = p j % 2) ∧
      objective (fun i j => (parityResidual C p i j : ℝ)) (used U) < 2 ∧
      ∀ x, SubtourFeasible x →
        1 < objective (fun i j => (parityResidual C p i j : ℝ)) x := by
  have hpar (i j) : p i % 2 = p j % 2 := by
    by_contra h
    obtain ⟨x,hx,_,_,_,heq⟩ := HalfCuts.TripleWeights.mixed_parity_residual hu hn C hs p hle hcost ⟨i,j,h⟩
    exact (hlow x hx).ne heq.symm
  have hcut (x : V → V → ℝ) : cutWeight x (oddPriceSet p) = 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    by_cases hi : p i % 2 = 1
    · have heq : oddPriceSet p = univ := by
        ext j
        simp [oddPriceSet,Nat.odd_iff,hpar j i,hi]
      simp [heq,cutWeight,crossWeight]
    · have heq : oddPriceSet p = ∅ := by
        ext j
        simp [oddPriceSet,Nat.odd_iff,hpar j i,hi]
      simp [heq,cutWeight,crossWeight]
  refine ⟨hpar,?_,?_⟩
  · rw [HalfCuts.SubtourFeasible.parity_residual_value hu.feasible C p hle,hcut] at hcost
    linarith
  · intro x hx
    have h := hlow x hx
    rw [HalfCuts.SubtourFeasible.parity_residual_value hx C p hle,hcut] at h
    linarith

#print axioms SubtourFeasible.parity_residual_value
#print axioms TripleWeights.mixed_parity_residual
#print axioms TripleWeights.common_parity_residual

end
end HalfCuts
