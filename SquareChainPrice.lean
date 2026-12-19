import SquareWalk
import RailRoutes

namespace RailBridge.Subdivision

open Finset

theorem square_chain_price {B : Type} [Fintype B] [DecidableEq B]
    (n : ℕ) (R : Equiv.Perm (B × Bool))
    (a : Equiv.Perm ((B × Fin n) × Bool))
    (t : (B × Fin n) × Bool → Bool)
    (π : (B × Fin n) × Bool → City B n)
    (hπ : ∀ p, π p = (p.1.1, if p.2 then p.1.2.succ else p.1.2.castSucc))
    (i : B × Bool → (B × Fin n) × Bool)
    (hi : ∀ p, π (i p) = tip n p)
    (ha : ∀ p, a (i p) = i (R p))
    (hd : ∀ p, a (a p) = p → π (a p) = π p)
    (hij : ∀ p, a (a p) ≠ p → ∃ z, i z = p)
    (c : City B n → City B n → ℝ)
    (hsym : ∀ x y, c x y = c y x) (hzero : ∀ x, c x x = 0)
    (htri : ∀ x y z, c x z ≤ c x y + c y z)
    (hcap : ∀ p, c (tip n p) (tip n (R p)) = 0)
    (w : B → ℝ)
    (hstep : ∀ b (s : Fin n), c (b, s.castSucc) (b, s.succ) ≤ w b) :
    (∑ u : ((B × Fin n) × Bool) × Bool,
      c (π u.1) (π (squareCaps a t u).1)) / 2 ≤
      ∑ b, (n : ℝ) * w b := by
  have hrow (p : (B × Fin n) × Bool) : c (π p) (π (a p)) = 0 := by
    by_cases hp : a (a p) = p
    · rw [hd p hp, hzero]
    · obtain ⟨z, rfl⟩ := hij p hp
      rw [ha, hi, hi, hcap]
  have hleft_one (p : (B × Fin n) × Bool) :
      c (π (a p)) (π p) = 0 := by
    rw [hsym, hrow]
  have hleft_two (p : (B × Fin n) × Bool) :
      c (π (a (a p))) (π p) ≤ 0 := by
    calc
      c (π (a (a p))) (π p) ≤
          c (π (a (a p))) (π (a p)) + c (π (a p)) (π p) := htri _ _ _
      _ = 0 := by rw [hsym (π (a (a p))), hrow (a p), hleft_one]; norm_num
  have hright_two (p : (B × Fin n) × Bool) :
      c (π p) (π (a (a p))) ≤ 0 := by
    calc
      c (π p) (π (a (a p))) ≤
          c (π p) (π (a p)) + c (π (a p)) (π (a (a p))) := htri _ _ _
      _ = 0 := by rw [hrow, hrow]; norm_num
  have hnear_left (p : (B × Fin n) × Bool) (b : Bool) :
      c (π (sidePort a t p b).1) (π p) ≤ 0 := by
    cases b <;> cases hp : t p <;> simp [sidePort, hp, hleft_one, hleft_two]
  have hnear_right (p : (B × Fin n) × Bool) (b : Bool) :
      c (π p) (π (sidePort a t p b).1) ≤ 0 := by
    cases b <;> cases hp : t p <;> simp [sidePort, hp, hrow, hright_two]
  have hlocal (p : (B × Fin n) × Bool) :
      c (π (sidePort a t p false).1) (π (sidePort a t p true).1) +
          c (π (sidePort a t p true).1) (π (sidePort a t (twin p) false).1) ≤
        c (π p) (π (twin p)) := by
    have h₁ := htri (π (sidePort a t p false).1) (π p)
      (π (sidePort a t p true).1)
    have h₂ := htri (π (sidePort a t p true).1) (π p)
      (π (sidePort a t (twin p) false).1)
    have h₃ := htri (π p) (π (twin p))
      (π (sidePort a t (twin p) false).1)
    linarith [hnear_left p false, hnear_right p true, hnear_left p true,
      hnear_right (twin p) false]
  let W := fun u : ((B × Fin n) × Bool) × Bool =>
    c (π u.1) (π (squareCaps a t u).1)
  have hsum : (∑ u, W u) ≤
      ∑ p : (B × Fin n) × Bool, c (π p) (π (twin p)) := by
    calc
      (∑ u, W u) = ∑ p, (W (sidePort a t p false) + W (sidePort a t p true)) :=
        RailBridge.sidePort_sum a t W
      _ ≤ ∑ p, c (π p) (π (twin p)) := by
        apply sum_le_sum
        intro p _
        simpa [W] using hlocal p
  have hcross (p : (B × Fin n) × Bool) :
      c (π p) (π (twin p)) ≤ w p.1.1 := by
    obtain ⟨⟨b, s⟩, e⟩ := p
    cases e
    · simpa [hπ, twin] using hstep b s
    · rw [hsym]
      simpa [hπ, twin] using hstep b s
  have hcross_sum :
      (∑ p : (B × Fin n) × Bool, c (π p) (π (twin p))) ≤
        ∑ p : (B × Fin n) × Bool, w p.1.1 :=
    sum_le_sum fun p _ => hcross p
  have hw_sum : (∑ p : (B × Fin n) × Bool, w p.1.1) =
      2 * ∑ b, (n : ℝ) * w b := by
    simp [Fintype.sum_prod_type]
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  change (∑ u, W u) / 2 ≤ _
  rw [hw_sum] at hcross_sum
  linarith

#print axioms square_chain_price

end RailBridge.Subdivision
