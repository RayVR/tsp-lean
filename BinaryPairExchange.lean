import CycleResidue

/-!
# Exchange between two independent sets over the binary field

A vector x assigns the columns to two classes. A vector u in the
kernel of B has a zero sum on each class if B (x * u) = 0 too.
Only u = 0 can do this when the two classes are independent.

For a specified sum B x, count such pairs (x,u) in two orders.
A nonzero u pairs x with x + u. At u = 0, use any nonzero kernel vector.
-/

namespace RailBridge.Binary

open Finset
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {E W : Type} [AddCommGroup W] (B : (E → 𝔽) →+ W)

/-- The two complementary classes of columns have no nonzero dependence. -/
def IndependentPair (x : E → 𝔽) : Prop :=
  ∀ u, B u = 0 → B (x * u) = 0 → u = 0

variable [Fintype E]

private theorem row_sum (b : W) (x : E → 𝔽) :
    (∑ u, if B x = b ∧ B u = 0 ∧ B (x * u) = 0 then (1 : 𝔽) else 0) =
      if B x = b ∧ IndependentPair B x then 1 else 0 := by
  by_cases hi : IndependentPair B x
  · rw [sum_eq_single (0 : E → 𝔽)]
    · simp [hi]
    · intro u _ hu
      exact if_neg (fun h => hu (hi u h.2.1 h.2.2))
    simp
  rw [if_neg (fun h => hi h.2)]
  unfold IndependentPair at hi
  push_neg at hi
  obtain ⟨v,hv,hw,hn⟩ := hi
  refine cancel_sum (fun u => (B u,B (x * u))) ?_ ?_ _ ?_
  · intro u v
    simp [mul_add]
  · exact fun h => hn (h (by simp [hv,hw]))
  intro u v h
  simp only [Prod.mk.injEq] at h
  rw [h.1,h.2]

private theorem column_sum (b : W) (hB : ¬ Function.Injective B) (u : E → 𝔽) :
    (∑ x, if B x = b ∧ B u = 0 ∧ B (x * u) = 0 then (1 : 𝔽) else 0) = 0 := by
  by_cases hu : B u = 0
  · by_cases hn : u = 0
    · subst u
      refine cancel_sum B B.map_add hB _ ?_
      intro x y h
      simp [h]
    have he : u * u = u := by
      funext e
      exact (show ∀ a : 𝔽, a * a = a by decide) _
    refine cancel_sum (fun x => (B x,B (x * u))) ?_ ?_ _ ?_
    · intro x y
      simp [add_mul]
    · exact fun h => hn (h (by simp [he,hu]))
    intro x y h
    simp only [Prod.mk.injEq] at h
    rw [h.1,h.2]
  simp [hu]

/-- For a dependent set of columns, the number of partitions into
two independent classes with a specified first sum is even. -/
theorem pair_parity (hB : ¬ Function.Injective B) (b : W) :
    (∑ x, if B x = b ∧ IndependentPair B x then (1 : 𝔽) else 0) = 0 := by
  simp_rw [← row_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun u _ => column_sum B b hB u)

/-- An exchange keeps the sum on each class. The columns are indexed,
so two equal columns remain distinct choices. -/
theorem pair_exchange (hB : ¬ Function.Injective B) {x : E → 𝔽} (hx : IndependentPair B x) :
    ∃ y, y ≠ x ∧ B y = B x ∧ IndependentPair B y := by
  by_contra! hn
  have h := pair_parity B hB (B x)
  rw [sum_eq_single x] at h
  · simp [hx] at h
  · intro y _ hy
    exact if_neg (fun hh => hn y hy hh.1 hh.2)
  simp

#print axioms pair_parity
#print axioms pair_exchange

end
end RailBridge.Binary
