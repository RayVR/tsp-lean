import TriangleBalancedSchedule
import TriangleHamiltonian

/-!
# Exact walk counts at the lower ratio

The count determines two requirements. One is divisibility by the number
of positions on a rail. The other is a uniform cover of that size.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- At the lower ratio, divisibility and the cover condition suffice.
Different occurrences of the same rail can change independently. -/
theorem triangle_count_iff (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (m : ℕ) :
    WalkPacking x m (m * (4 * (n : ℝ) + 6) / (3 * (n + 2))) ↔
      ∃ k : ℕ, m = 3 * k ∧ n + 2 ∣ k ∧ HamiltonianCover R k := by
  constructor
  · intro hp
    exact (cover_of_sharp_packing hn hsize hR (no_two_cycle hR htri) htri
      hv hx (by positivity) (by apply le_of_eq; field_simp; ring) hp).2
  rintro ⟨k,rfl,⟨t,hkt⟩,D,hD,hcount,hconn⟩
  have he : k = t * (n + 2) := hkt.trans (Nat.mul_comm _ _)
  have hp := triangle_balanced_schedule hn he (rails_cover n) (rails_length n)
    hx hv hR htri D hD hcount hconn
  convert hp using 1
  rw [he]
  push_cast
  field_simp
  ring

#print axioms triangle_count_iff

end

end RailBridge.Subdivision
