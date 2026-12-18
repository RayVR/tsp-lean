import ThresholdGap

/-!
# A parity residual reduction

Endpoint prices split an integer cost into a cut term and a nonnegative residual.
A mixed parity forces the residual below one on a triple projection.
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

/-- A mixed endpoint parity leaves a zero-residual subtour point. -/
theorem TripleWeights.mixed_parity_residual {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (C : V → V → ℕ) (hs : ∀ i j, C i j = C j i) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j)
    (hcost : objective (fun i j => (C i j : ℝ)) (used U) <
      (∑ i, (p i : ℝ)) + 2)
    (hmix : ∃ i j, p i % 2 ≠ p j % 2) :
    ∃ x, SubtourFeasible x ∧
      objective (fun i j => (parityResidual C p i j : ℝ)) x = 0 ∧
      (∀ i j, 0 < parityResidual C p i j → x i j = 0) ∧
      objective (fun i j => (C i j : ℝ)) x =
        (∑ i, (p i : ℝ)) + cutWeight x (oddPriceSet p) / 2 ∧
      objective (fun i j => (parityResidual C p i j : ℝ)) (used U) < 1 ∧
      (2 ≤ (oddPriceSet p).card → 2 ≤ (oddPriceSet p)ᶜ.card →
        objective (fun i j => (parityResidual C p i j : ℝ)) (used U) < 2 / 3) := by
  let A := oddPriceSet p
  let f := parityResidual C p
  have hproper := oddPriceSet_proper p hmix
  have hvalue := HalfCuts.SubtourFeasible.parity_residual_value hu.feasible C p hle
  have hcut := hu.feasible.subtour A hproper.1 hproper.2
  have hflt : objective (fun i j => (f i j : ℝ)) (used U) < 1 := by
    dsimp only [A, f] at hcut ⊢
    linarith
  have hfs (i j : V) : f i j = f j i := by
    unfold f parityResidual
    rw [hs]
    simp [add_comm]
  obtain ⟨x, hx, hz, hsupp⟩ := below_one hu hn f hfs hflt
  refine ⟨x, hx, hz, hsupp, ?_, hflt, ?_⟩
  · rw [HalfCuts.SubtourFeasible.parity_residual_value hx C p hle, hz, add_zero]
  · intro hA hAc
    have hstrong := hu.cut_slack A ⟨hA, hAc⟩
    unfold slack at hstrong
    dsimp only [A, f] at hstrong ⊢
    linarith

/-- A singleton parity class gives an exact one-unit residual cost. -/
theorem TripleWeights.singleton_parity_residual {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (C : V → V → ℕ) (hs : ∀ i j, C i j = C j i) (p : V → ℕ)
    (hle : ∀ i j, p i + p j ≤ 2 * C i j)
    (hcost : objective (fun i j => (C i j : ℝ)) (used U) <
      (∑ i, (p i : ℝ)) + 2)
    (hmix : ∃ i j, p i % 2 ≠ p j % 2)
    (hsingle : (oddPriceSet p).card = 1 ∨ (oddPriceSet p)ᶜ.card = 1) :
    ∃ x, SubtourFeasible x ∧
      objective (fun i j => (parityResidual C p i j : ℝ)) x = 0 ∧
      (∀ i j, 0 < parityResidual C p i j → x i j = 0) ∧
      objective (fun i j => (C i j : ℝ)) x = (∑ i, (p i : ℝ)) + 1 := by
  obtain ⟨x, hx, hz, hsupp, hvalue, _, _⟩ :=
    HalfCuts.TripleWeights.mixed_parity_residual hu hn C hs p hle hcost hmix
  have hcut : cutWeight x (oddPriceSet p) = 2 := by
    rcases hsingle with h | h
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      rw [hi]
      exact hx.degree_two i
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      rw [← cutWeight_compl hx.symm, hi]
      exact hx.degree_two i
  refine ⟨x, hx, hz, hsupp, ?_⟩
  rw [hvalue, hcut]
  ring

#print axioms SubtourFeasible.parity_residual_value
#print axioms TripleWeights.mixed_parity_residual
#print axioms TripleWeights.singleton_parity_residual

end
end HalfCuts
