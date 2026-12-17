import ExactOne

/-!
# Nearest sign vector

An assignment `x₀` has the minimum number of equations with incorrect parity.
The sign vector `fun i => parity P x₀ i ^^ b i` moves that minimum to the all-false assignment.
-/

namespace XorTour
open XorExpansion Finset

private theorem parity_xor {n : ℕ} (P : Ports n) (x y : Var n → Bool) (i : Eqn n) :
    parity P (fun v => x v ^^ y v) i = (parity P x i ^^ parity P y i) := by
  simp only [parity, Bool.xor_assoc]
  rw [Bool.xor_left_comm (y (port P i 0)) (x (port P i 1)),
    Bool.xor_left_comm (y (port P i 1)) (x (port P i 2)),
    Bool.xor_left_comm (y (port P i 0)) (x (port P i 2))]

/-- The sign vector `b'` has `n` or more nonzero entries.
The all-false assignment has the minimum number of equations with incorrect parity for `b'`. -/
theorem nearest_signs {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (h : ∀ x, n ≤ (univ.filter fun i => parity P x i ≠ b i).card) :
    ∃ b' : Eqn n → Bool, n ≤ (univ.filter fun i => b' i = true).card ∧
      ∀ x, (univ.filter fun i => b' i = true).card ≤
        (univ.filter fun i => parity P x i ≠ b' i).card := by
  obtain ⟨x₀, -, hx₀⟩ :=
    exists_min_image (univ : Finset (Var n → Bool))
      (fun x => (univ.filter fun i => parity P x i ≠ b i).card) univ_nonempty
  let b' : Eqn n → Bool := fun i => parity P x₀ i ^^ b i
  have hzero :
      (univ.filter fun i => b' i = true) = (univ.filter fun i => parity P x₀ i ≠ b i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, b']
    cases parity P x₀ i <;> cases b i <;> decide
  refine ⟨b', hzero.symm ▸ h x₀, fun x => ?_⟩
  have hshift :
      (univ.filter fun i => parity P x i ≠ b' i) =
        (univ.filter fun i => parity P (fun v => x v ^^ x₀ v) i ≠ b i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, b', parity_xor]
    cases parity P x i <;> cases parity P x₀ i <;> cases b i <;> decide
  rw [hzero, hshift]
  exact hx₀ (fun v => x v ^^ x₀ v) (mem_univ _)

#print axioms nearest_signs

end XorTour
