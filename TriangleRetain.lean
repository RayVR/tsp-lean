import StrictTriangles
import RailEndpoint

/-!
# A cover with one rail for connectivity

Each edge of a matching connects its complement.
Use each edge in turn.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- Use one matched rail for connectivity. All other matched rails may change
at the same time. -/
theorem retain_one_packing (hn : 0 < n)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {d k : ℕ} (hd : Fintype.card I = 3 * d)
    (D : Fin (3 * k) → Finset I) (hD : ∀ j, Matching R (D j))
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hconn : ∀ j, ∀ i ∈ D j, ∀ g : I × Bool → Bool,
      (∀ p, g p = g (R p)) →
      (∀ u, u ∉ D j → g (u,false) = g (u,true)) →
      g (i,false) = g (i,true) → ∀ p q, g p = g q) :
    WalkPacking x (3 * k * (d * (n + 2))) (k * ((d : ℝ) * (4 * n + 6) + 2)) := by
  letI : Nonempty I := ⟨r.1⟩
  have hd0 := Fintype.card_pos (α := I)
  have hpos : 1 ≤ d := by omega
  have hlength : ∀ i : I, 2 ≤ (rails n i).length := by
    intro i
    rw [rails_length]
    omega
  have hN : d - 1 ≤ d * (n + 2) := by rw [Nat.mul_add]; omega
  have hs (j) : HasSchedule R (fun i => (rails n i).length - 1)
      (D j) (d * (n + 2)) (d - 1) := by
    have hh : (D j).card = d := by
      have h := (hD j).card
      omega
    rw [← hh]
    apply retain_one_schedule _ (hconn j)
    intro i
    rw [rails_length]
    omega
  have hp := strict_packing_of_cover (rails_cover n) hlength hx hv hR htri D hD hcount hN hs
  have he : 2 * (((2 * k * (d * (n + 2)) - k * (d - 1)) : ℕ) : ℝ) =
      k * ((d : ℝ) * (4 * n + 6) + 2) := by
    have hsub : k * (d - 1) ≤ 2 * k * (d * (n + 2)) := by
      calc
        _ ≤ k * (d * (n + 2)) := Nat.mul_le_mul_left _ hN
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.cast_sub hsub, Nat.cast_mul k (d - 1), Nat.cast_sub hpos]
    push_cast
    ring
  rwa [he] at hp

#print axioms retain_one_packing

end

end RailBridge.Subdivision
