import FiveWalk
import SignedLoads

/-!
# Exact counts on the pentagon sides

Each matching has the same number of rows. Each side occurs in two thirds of all rows, with multiplicity.
-/

namespace CircuitSwitch
open Finset RailBridge

variable {I E J : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype J]

/-- Use the initial index of each side. An attachment adds two copies of the side. -/
def sideCopies (q : (I × Fin 5) ≃ (E × Bool)) (d : I → Bool)
    (F : Finset (I × Fin 5)) (z : E × Bool) : ℕ :=
  (if q.symm z ∈ sides d then 1 else 0) + (if q.symm z ∈ F then 2 else 0)

omit [DecidableEq E] in
theorem sideCopies_price (q : (I × Fin 5) ≃ (E × Bool)) (d : I → Bool)
    (F : Finset (I × Fin 5)) (w : E × Bool → ℝ) :
    (∑ z, (sideCopies q d F z : ℝ) * w z) =
      (∑ z ∈ sides d, w (q z)) + 2 * ∑ z ∈ F, w (q z) := by
  rw [← Equiv.sum_comp q]
  simp [sideCopies, add_mul, sum_add_distrib, ite_mul, sum_ite_mem, mul_sum]

theorem side_schedule (q : J → (I × Fin 5) ≃ (E × Bool))
    (hw : ∀ w : E × Bool → ℝ, ∃ (d : J → I → Bool) (F : J → Finset (I × Fin 5)),
      (∀ j, Connected (tags (q j)) (sides (d j) ∪ F j)) ∧
      (∑ j, ((∑ z ∈ sides (d j), w (q j z)) + 2 * ∑ z ∈ F j, w (q j z))) ≤
        (Fintype.card J : ℝ) * (2/3 * ∑ z, w z)) :
    ∃ t : ℕ, 0 < t ∧
      ∃ (d : Fin (3*t) → J → I → Bool) (F : Fin (3*t) → J → Finset (I × Fin 5)),
        (∀ a j, Connected (tags (q j)) (sides (d a j) ∪ F a j)) ∧
        ∀ z, (∑ a, ∑ j, sideCopies (q j) (d a j) (F a j) z) = 2*t*Fintype.card J := by
  classical
  let X := {x : (J → I → Bool) × (J → Finset (I × Fin 5)) //
    ∀ j, Connected (tags (q j)) (sides (x.1 j) ∪ x.2 j)}
  let L (x : X) (z : E × Bool) := ∑ j, sideCopies (q j) (x.val.1 j) (x.val.2 j) z
  obtain ⟨t,ht,f,hf⟩ := signed_load 3 (by decide) L (fun _ => 2 * Fintype.card J)
    (fun w => by
      obtain ⟨d,F,hc,h⟩ := hw w
      refine ⟨⟨(d,F),hc⟩,?_⟩
      simp only [L,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,sum_mul]
      rw [sum_comm]
      simp_rw [sideCopies_price]
      rw [← mul_sum]
      exact h.trans (le_of_eq (by ring)))
  refine ⟨t,ht,fun a => (f a).val.1,fun a => (f a).val.2,fun a => (f a).property,fun z => ?_⟩
  exact (hf z).trans (by ring)

#print axioms side_schedule

end CircuitSwitch
