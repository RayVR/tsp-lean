import JoinCuts

/-!
# Parity at the ports of a vertex

Each external edge contributes one incidence at each of its ends.
The sum includes the two incidences of a loop.
-/

namespace RailBridge.Join

open Finset

noncomputable section

variable {k : ℕ}

private def incidenceCoeff {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin k × Fin k) (v : V) (p : Fin k) : ZMod 2 :=
  ∑ e, ((if (g e).1 = v ∧ (t e).1 = p then 1 else 0) +
    (if (g e).2 = v ∧ (t e).2 = p then 1 else 0))

private def portMask {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin k × Fin k) (v : V) : Finset (Fin k) :=
  univ.filter fun p ↦ incidenceCoeff g t v p ≠ 0

private theorem zmod_two_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  apply ZMod.val_injective
  have hp : 0 < x.val := ZMod.val_pos.mpr h
  have hl := ZMod.val_lt x
  have hone : x.val = 1 := by omega
  simp [hone, ZMod.val_one]

private theorem mask_sum {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin k × Fin k) (v : V)
    (f : Fin k → ZMod 2) :
    (∑ p ∈ portMask g t v, f p) = ∑ p, incidenceCoeff g t v p * f p := by
  rw [portMask, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : incidenceCoeff g t v p = 0
  · simp [h]
  · rw [if_pos h, zmod_two_one h, one_mul]

private theorem incidence_identity {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (g : E → V × V) (t : E → Fin k × Fin k)
    (f : V → Fin k → ZMod 2) :
    (∑ e, (f (g e).1 (t e).1 + f (g e).2 (t e).2)) =
      ∑ v, ∑ p ∈ portMask g t v, f v p := by
  rw [show (∑ v, ∑ p ∈ portMask g t v, f v p) =
      ∑ v, ∑ p, incidenceCoeff g t v p * f v p by
    apply sum_congr rfl
    intro v _
    exact mask_sum g t v (f v)]
  unfold incidenceCoeff
  simp only [sum_add_distrib, add_mul, sum_mul]
  rw [sum_comm (f := fun v p ↦
    ∑ e, (if (g e).1 = v ∧ (t e).1 = p then 1 else 0) * f v p)]
  rw [sum_comm (f := fun v p ↦
    ∑ e, (if (g e).2 = v ∧ (t e).2 = p then 1 else 0) * f v p)]
  simp_rw [sum_comm (f := fun v e ↦
    (if (g e).1 = v ∧ (t e).1 = _ then 1 else 0) * f v _)]
  simp_rw [sum_comm (f := fun v e ↦
    (if (g e).2 = v ∧ (t e).2 = _ then 1 else 0) * f v _)]
  rw [sum_comm (f := fun p e ↦ ∑ v,
    (if (g e).1 = v ∧ (t e).1 = p then 1 else 0) * f v p)]
  rw [sum_comm (f := fun p e ↦ ∑ v,
    (if (g e).2 = v ∧ (t e).2 = p then 1 else 0) * f v p)]
  conv_lhs => rw [← sum_add_distrib]
  conv_rhs => rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp [ite_and]

theorem port_masks {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : E → V × V) (t : E → Fin k × Fin k)
    (he : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = 0) :
    ∃ M : V → Finset (Fin k),
      (∀ v, Even (M v).card) ∧
      ∀ f : V → Fin k → ZMod 2,
        (∑ e, (f (g e).1 (t e).1 + f (g e).2 (t e).2)) =
          ∑ v, ∑ p ∈ M v, f v p := by
  refine ⟨portMask g t, ?_, incidence_identity g t⟩
  intro v
  let q : V → ZMod 2 := fun x ↦ if x = v then 1 else 0
  have hq := he q
  have hi := incidence_identity g t (fun x _ ↦ q x)
  have hz : ((portMask g t v).card : ZMod 2) = 0 := by
    rw [hq] at hi
    simpa [q] using hi.symm
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hz)

#print axioms port_masks

end
end RailBridge.Join
