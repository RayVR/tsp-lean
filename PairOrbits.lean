import SquarePorts

/-!
# Terminal pairs of two involutions

Apply the two involutions in sequence. Stop at the first fixed point of the second involution.
The reverse path has a different terminal.
-/

namespace RailBridge

open Function

variable {X : Type}

/-- A path to the opposite mark contains a terminal.
Delete the two outer steps for the induction. -/
private theorem meets_terminal (T P : Equiv.Perm X)
    (hT : ∀ p, T (T p) = p) (hn : ∀ p, T p ≠ p) (hP : ∀ p, P (P p) = p)
    (n : ℕ) (p : X) (he : (P.trans T)^[n] p = T p)
    (hb : ∀ m < n, P ((P.trans T)^[m] p) ≠ (P.trans T)^[m] p) : False := by
  let F := P.trans T
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => exact hn p he.symm
    | succ k =>
      cases k with
      | zero => exact hb 0 (by decide) (T.injective he)
      | succ k =>
        apply ih k (by omega) (F p)
        · apply F.injective
          change F (F^[k] (F p)) = _
          rw [← iterate_succ_apply' F, ← iterate_succ_apply F]
          change (P.trans T)^[k+1+1] p = _
          rw [he]
          change T p = T (P (T (T (P p))))
          rw [hT, hP]
        · intro m hm
          simpa only [iterate_succ_apply] using hb (m+1) (by omega)

/-- The first terminal in the forward direction has the other terminal as its mate. -/
theorem first_terminal [Fintype X] (T P : Equiv.Perm X)
    (hT : ∀ p, T (T p) = p) (hn : ∀ p, T p ≠ p) (hP : ∀ p, P (P p) = p)
    (hall : ∀ g : X → Bool, (∀ p, g (T p) = g p) →
      (∀ p, g (P p) = g p) → (∀ p, P p = p → g p = true) → ∀ p, g p = true) :
    ∃ f U : X → X, (∀ p, P (f p) = f p) ∧ (∀ p, P p = p → f p = p) ∧
      (∀ p, P p = p → P (U p) = U p) ∧ (∀ p, P p = p → U (U p) = p) ∧
      (∀ p, P p = p → U p ≠ p) ∧ (∀ p, f (T p) = U (f p)) ∧
      (∀ p, P p ≠ p → f (P p) = U (f p)) := by
  classical
  let F := P.trans T
  let H := fun x => ∃ n : ℕ, P (F^[n] x) = F^[n] x
  have hf (p) : H (F p) ↔ H p := by
    constructor
    · rintro ⟨n, h⟩
      exact ⟨n+1, by simpa only [iterate_succ_apply] using h⟩
    · rintro ⟨n, h⟩
      refine ⟨n + orderOf F - 1, ?_⟩
      have he : F^[n + orderOf F - 1] (F p) = F^[n] p := by
        rw [← iterate_succ_apply, show (n + orderOf F - 1).succ = n + orderOf F by have := orderOf_pos F; omega,
          iterate_add_apply, ← Equiv.Perm.coe_pow F (orderOf F), pow_orderOf_eq_one]
        rfl
      rwa [he]
  have hp (p) : H (T p) ↔ H (P p) := by
    simpa [F, hP] using hf (P p)
  have all (p) : H p := by
    have hh := hall (fun x => decide (H x ∧ H (T x)))
      (fun x => by simp [hT, and_comm])
      (fun x => by simp only [decide_eq_decide, hp, hP, and_comm])
      (fun x hx => by
        have h : H x := ⟨0,hx⟩
        simp [hp, hx, h]) p
    exact (of_decide_eq_true hh).1
  let d := fun x => Nat.find (all x)
  let f := fun x => F^[d x] x
  have hend (x) : P (f x) = f x := Nat.find_spec (all x)
  have hself (x) (hx : P x = x) : f x = x := by
    have h : d x = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (all x) (m := 0) hx)
    simp [f, h]
  have step (x) (hx : P x ≠ x) : d x = d (F x) + 1 := by
    apply (Nat.find_eq_iff _).mpr
    refine ⟨by simpa only [iterate_succ_apply] using hend (F x), ?_⟩
    rintro (_ | m) hl
    · exact hx
    · rw [iterate_succ_apply]
      exact Nat.find_min (all (F x)) (Nat.lt_of_succ_lt_succ hl)
  have eq (x) (hx : P x ≠ x) : f x = f (F x) := by
    unfold f
    rw [step x hx, iterate_succ_apply]
  have rev (x) (hx : P x ≠ x) : f (P x) = f (T x) := by
    simpa [F,hP] using eq (P x) (fun h => hx (P.injective h))
  have mate (x) : f (T x) = f (T (f x)) := by
    generalize e : d x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : P x = x
      · rw [hself x h]
      · calc
          _ = f (P x) := (rev x h).symm
          _ = f (T (F x)) := by simp [F,hT]
          _ = f (T (f (F x))) := ih _ (by rw [← e,step x h]; omega) (F x) rfl
          _ = _ := by rw [← eq x h]
  refine ⟨f, fun x => f (T x), hend, hself, fun x _ => hend _, ?_, ?_, mate, ?_⟩
  · intro p h
    change f (T (f (T p))) = p
    rw [← mate, hT, hself p h]
  · intro p _ he
    apply meets_terminal T P hT hn hP (d (T p)) (T p)
    · rw [hT]
      exact he
    · exact fun _ h => Nat.find_min (all (T p)) h
  · exact fun x h => (rev x h).trans (mate x)

#print axioms first_terminal

end RailBridge
