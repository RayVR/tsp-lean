import PartitionCharge
import EvenComponents

/-!
# A partition bound with edge reserves

Each cut of a nonempty strict subset has a minimum of four edges.
The proof applies `partition_edges` with zero vertex charges and subtracts the edge reserves.
-/

namespace RailBridge.Uniform
open Finset

private lemma crossings_ge_two_mul {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (t : V → V) (hm : 1 < (univ.image t).card) :
    2 * (univ.image t).card ≤ (univ.filter fun e => t (g e).1 ≠ t (g e).2).card := by
  have hcut : ∀ j ∈ univ.image t, (∃ v, t v ≠ j) →
      4 ≤ (univ.filter fun e =>
        decide (t (g e).1 = j) ≠ decide (t (g e).2 = j)).card +
        ∑ _v ∈ univ.filter (fun v => t v = j), (0 : ℕ) := by
    intro j hj ⟨w, hw⟩
    obtain ⟨v, _, rfl⟩ := mem_image.mp hj
    let U := univ.filter fun x => t x = t v
    have hne : U.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
    have huniv : U ≠ univ := fun h => by
      have hwU : w ∈ U := h.symm ▸ mem_univ w
      exact hw (mem_filter.mp hwU).2
    have hbd : border g U =
        univ.filter fun e => decide (t (g e).1 = t v) ≠ decide (t (g e).2 = t v) := by
      ext e
      by_cases h1 : t (g e).1 = t v <;> by_cases h2 : t (g e).2 = t v <;>
        simp [border, U, h1, h2]
    simpa [hbd] using h4 U hne huniv
  have hpe := partition_edges g t 4 (fun _ => 0) hcut hm
  simp only [sum_const_zero, add_zero] at hpe
  omega

/-- The number of parts is less than or equal to one plus the half-weight of edges between parts. -/
theorem reserve_partition {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e ∧ a e ≤ 1) (hs : ∑ e, a e ≤ 2)
    (t : V → V) :
    ((univ.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then (1 - a e) / 2 else 0 := by
  let X := univ.filter fun e => t (g e).1 ≠ t (g e).2
  by_cases hm : (univ.image t).card ≤ 1
  · have h1 : ((univ.image t).card : ℝ) ≤ 1 := by exact_mod_cast hm
    have hsum : 0 ≤ ∑ e, if t (g e).1 ≠ t (g e).2 then (1 - a e) / 2 else 0 := by
      refine sum_nonneg fun e _ => ?_
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr (ha e).2) (by norm_num)
      · exact le_rfl
    linarith
  · have h2 : 2 * (univ.image t).card ≤ X.card :=
      crossings_ge_two_mul g h4 t (Nat.lt_of_not_ge hm)
    have h2R : 2 * ((univ.image t).card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast h2
    have hax : ∑ e ∈ X, a e ≤ 2 := by
      calc
        ∑ e ∈ X, a e = ∑ e, if t (g e).1 ≠ t (g e).2 then a e else 0 := by
          rw [sum_filter]
        _ ≤ ∑ e, a e := by
          refine sum_le_sum fun e _ => ?_
          split_ifs
          · exact le_rfl
          · exact (ha e).1
        _ ≤ 2 := hs
    have hrew : (∑ e, if t (g e).1 ≠ t (g e).2 then (1 - a e) / 2 else 0) =
        ((X.card : ℝ) - ∑ e ∈ X, a e) / 2 := by
      rw [← sum_filter, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    linarith

#print axioms reserve_partition

end RailBridge.Uniform
