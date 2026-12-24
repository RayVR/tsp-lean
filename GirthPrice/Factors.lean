import ComponentBorders
import CycleMidpoint.Minority
import FreeSpan
import ManyPairs.ExchangeRows

/-!
# Two complementary even covers
-/

namespace RailBridge.Uniform
open Finset Paired
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- A loopless quartic graph has two complementary even covers. -/
theorem quartic_two_rows (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ X : Finset E, EvenState g X ∧ EvenState g (univ \ X) ∧
      (∀ v : V, (X ∩ Paired.star g v).Nonempty) ∧
      ∀ v : V, ((univ \ X) ∩ Paired.star g v).Nonempty := by
  let A : Bool → Finset E := fun b => if b then univ else ∅
  have hA : ∀ i, EvenState g (A i) := by
    intro i
    cases i
    · intro f
      simp [A]
    · simpa [A] using CycleMidpoint.quartic_even hq
  obtain ⟨Y, hY, hcount, hbalance⟩ :=
    balance_rows hl hA
  have hAcount (e : E) : (∑ i, if e ∈ A i then 1 else 0 : ℕ) = 1 := by
    rw [Fintype.sum_bool]
    simp [A]
  have hcomp : Y true = univ \ Y false := by
    ext e
    have hc := hcount e
    rw [hAcount e] at hc
    rw [Fintype.sum_bool] at hc
    by_cases h0 : e ∈ Y false <;> by_cases h1 : e ∈ Y true <;>
      simp [h0, h1] at hc ⊢
  have hdegree (v : V) : ∑ i, (Y i ∩ star g v).card = 4 := by
    rw [sum_inter_counts]
    calc
      (∑ e ∈ star g v, ∑ i, if e ∈ Y i then 1 else 0) =
          ∑ _e ∈ star g v, 1 := by
        apply sum_congr rfl
        intro e _
        rw [hcount e, hAcount e]
      _ = 4 := by simp [hq.degree]
  have hcovered (v : V) (i : Bool) : (Y i ∩ star g v).Nonempty := by
    apply covered_of_balance (hbalance v) _ i
    rw [hdegree v]
    simp
  refine ⟨Y false, hY false, ?_, ?_, ?_⟩
  · rw [← hcomp]
    exact hY true
  · intro v
    exact hcovered v false
  · intro v
    rw [← hcomp]
    exact hcovered v true

#print axioms quartic_two_rows

end
end RailBridge.Uniform

/-!
# Repairs for a factor

Each part that contains all incident factor edges has at least as many edges as vertices.
-/

namespace RailBridge.Uniform

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [DecidableEq E] in
/-- Parts with a large boundary can offset the cost of smaller cuts. -/
theorem total_boundary {q d : ℕ} (C : Finpartition (univ : Finset V))
    (hp : (∑ A ∈ C.parts, (2 * q - (border g A).card)) ≤ 2 * q + d) :
    2 * q * C.parts.card ≤ 2 * q + d + ∑ A ∈ C.parts, (border g A).card := by
  have htotal : 2 * q * C.parts.card ≤
      (∑ A ∈ C.parts, (2 * q - (border g A).card)) +
        ∑ A ∈ C.parts, (border g A).card := by
    calc
      2 * q * C.parts.card = ∑ _A ∈ C.parts, 2 * q := by simp [mul_comm]
      _ ≤ ∑ A ∈ C.parts,
          ((2 * q - (border g A).card) + (border g A).card) :=
        sum_le_sum fun _ _ ↦ by omega
      _ = (∑ A ∈ C.parts, (2 * q - (border g A).card)) +
          ∑ A ∈ C.parts, (border g A).card := sum_add_distrib
  exact htotal.trans (Nat.add_le_add_right hp _)

private theorem part_border_count_le_two (C : Finpartition (univ : Finset V)) (e : E) :
    (C.parts.filter fun A => e ∈ border g A).card ≤ 2 := by
  apply (card_le_card (t := {C.part (g e).1, C.part (g e).2}) ?_).trans
    ((card_insert_le _ _).trans_eq (by simp))
  intro A hA
  obtain ⟨hAp, heA⟩ := mem_filter.mp hA
  by_cases h₁ : (g e).1 ∈ A
  · have hEq : A = C.part (g e).1 := (C.part_eq_of_mem hAp h₁).symm
    simp [hEq]
  · have h₂ : (g e).2 ∈ A := Classical.byContradiction fun h₂ =>
      mem_border.mp heA (iff_of_false h₁ h₂)
    have hEq : A = C.part (g e).2 := (C.part_eq_of_mem hAp h₂).symm
    simp [hEq]

/-- Each deleted edge contributes its weight to at most two component cuts. -/
private theorem weighted_border_sum_le (w : E → ℕ) (D : Finset E) :
    ∑ A ∈ (clusters g (univ \ D) univ).parts, ∑ e ∈ border g A, w e ≤
      2 * ∑ e ∈ D, w e := by
  let C := clusters g (univ \ D) univ
  have hsub (A : Finset V) (hA : A ∈ C.parts) : border g A ⊆ D :=
    component_border hA
  have hrestrict (A : Finset V) (hA : A ∈ C.parts) :
      (∑ e ∈ border g A, w e) = ∑ e ∈ D, if e ∈ border g A then w e else 0 := by
    symm
    rw [sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter,
      inter_eq_right.mpr (hsub A hA)]
  calc
    ∑ A ∈ C.parts, ∑ e ∈ border g A, w e =
        ∑ A ∈ C.parts, ∑ e ∈ D, if e ∈ border g A then w e else 0 :=
      sum_congr rfl hrestrict
    _ = ∑ e ∈ D, ∑ A ∈ C.parts, if e ∈ border g A then w e else 0 := by
      rw [sum_comm]
    _ ≤ ∑ e ∈ D, 2 * w e := by
      apply sum_le_sum
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right (w e) (part_border_count_le_two C e)
    _ = 2 * ∑ e ∈ D, w e := by rw [mul_sum]

/-- Weighted component cuts bound the repair rank of an even edge cover. -/
theorem weighted_factor_rank [Nonempty V] {q d : ℕ} (hall : Connected g univ)
    {X : Finset E} (he : EvenState g X)
    (hv : ∀ v, (X ∩ Paired.star g v).Nonempty) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℕ)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card ∧
        Disjoint X (border g A)) →
      2 * q * C.parts.card ≤
        2 * q + d + ∑ A ∈ C.parts, ∑ e ∈ border g A, w e)
    (P : Finset E) :
    2 * q * repairRank g X P ≤ 2 * (∑ e ∈ P \ X, w e) + d := by
  classical
  let C := clusters g (X ∪ Pᶜ) univ
  have hpart (A : Finset V) (hA : A ∈ C.parts) :
      Joins g univ A ∧ A.card ≤ (inside g A).card ∧ Disjoint X (border g A) := by
    obtain ⟨_, _, hjoin, hdisj⟩ := mem_clusters.mp hA
    rw [across_full] at hdisj
    have hx : Disjoint X (border g A) := hdisj.mono_left subset_union_left
    have hlow : 2 * A.card ≤ ∑ v ∈ A, (X ∩ Paired.star g v).card := by
      calc
        2 * A.card = ∑ _v ∈ A, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => by
          obtain ⟨n, hn⟩ := CycleMidpoint.degree_even he v
          have := card_pos.mpr (hv v)
          omega
    rw [CycleMidpoint.shore_degrees hl, disjoint_iff_inter_eq_empty.mp hx, card_empty] at hlow
    exact ⟨joins_mono hjoin (subset_univ _),
      (show A.card ≤ (X ∩ inside g A).card by omega).trans
        (card_le_card inter_subset_right), hx⟩
  have hp := hpack C hpart
  let D := (univ : Finset E) \ (X ∪ Pᶜ)
  have hfree : (univ : Finset E) \ D = X ∪ Pᶜ := by
    ext e
    simp [D]
  have hpaid : D = P \ X := by
    ext e
    simp [D, and_comm]
  have hborders := weighted_border_sum_le (g := g) w D
  rw [hfree, hpaid] at hborders
  have hbound : 2 * q * C.parts.card ≤
      2 * q + d + 2 * (∑ e ∈ P \ X, w e) :=
    hp.trans (Nat.add_le_add_left hborders _)
  have hrank : C.parts.card = repairRank g X P + 1 := parts_repair hall X P
  rw [hrank, Nat.mul_add, Nat.mul_one] at hbound
  omega

/-- The unweighted cut bound is the unit-weight specialization. -/
theorem factor_rank_bound [Nonempty V] {q d : ℕ} (hall : Connected g univ)
    {X : Finset E} (he : EvenState g X)
    (hv : ∀ v, (X ∩ Paired.star g v).Nonempty) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card ∧
        Disjoint X (border g A)) →
      2 * q * C.parts.card ≤ 2 * q + d + ∑ A ∈ C.parts, (border g A).card)
    (P : Finset E) :
    2 * q * repairRank g X P ≤ 2 * (P \ X).card + d := by
  simpa using weighted_factor_rank hall he hv hl (fun _ => 1) (fun C hC => by
    simpa using hpack C hC) P

#print axioms weighted_factor_rank
#print axioms factor_rank_bound

end
end RailBridge.Uniform
