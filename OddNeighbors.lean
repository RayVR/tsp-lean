import Mathlib.Tactic

/-!
A large union of 3-element sets has many vertices of odd multiplicity.
-/

namespace XorExpansion
open Finset

/-- If `7 * S.card ≤ 4 * (S.biUnion R).card`, the union has a minimum of `S.card / 2` vertices of odd multiplicity. -/
theorem odd_neighbors {I V : Type} [DecidableEq V]
    (R : I → Finset V) (hR : ∀ i, (R i).card = 3) (S : Finset I)
    (hex : 7*S.card ≤ 4*(S.biUnion R).card) :
    S.card ≤ 2*((S.biUnion R).filter (fun v => Odd (S.filter (fun i => v ∈ R i)).card)).card := by
  have hdouble : ∑ v ∈ S.biUnion R, (S.filter (fun i => v ∈ R i)).card = 3 * S.card := by
    calc
      ∑ v ∈ S.biUnion R, (S.filter (fun i => v ∈ R i)).card
          = ∑ v ∈ S.biUnion R, ∑ i ∈ S, if v ∈ R i then 1 else 0 := by
              simp only [card_filter]
      _ = ∑ i ∈ S, ∑ v ∈ S.biUnion R, if v ∈ R i then 1 else 0 := sum_comm
      _ = ∑ i ∈ S, ((S.biUnion R).filter (fun v => v ∈ R i)).card := by
              simp only [card_filter]
      _ = ∑ i ∈ S, (R i).card := by
              refine sum_congr rfl fun i hi => ?_
              rw [filter_mem_eq_inter, inter_eq_right.mpr (subset_biUnion_of_mem R hi)]
      _ = 3 * S.card := by
              simp [hR, mul_comm]
  have hbound :
      2 * (S.biUnion R).card ≤
        ∑ v ∈ S.biUnion R, (S.filter (fun i => v ∈ R i)).card +
          ((S.biUnion R).filter (fun v => Odd (S.filter (fun i => v ∈ R i)).card)).card := by
    calc
      2 * (S.biUnion R).card = ∑ _v ∈ S.biUnion R, 2 := by
        simp [mul_comm]
      _ ≤ ∑ v ∈ S.biUnion R,
            ((S.filter (fun i => v ∈ R i)).card +
              if Odd (S.filter (fun i => v ∈ R i)).card then 1 else 0) := by
        refine sum_le_sum fun v hv => ?_
        rcases mem_biUnion.mp hv with ⟨i, hiS, hvi⟩
        have hpos : 0 < (S.filter (fun i => v ∈ R i)).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨hiS, hvi⟩⟩
        split_ifs with hodd
        · omega
        · rw [Nat.odd_iff] at hodd
          omega
      _ = ∑ v ∈ S.biUnion R, (S.filter (fun i => v ∈ R i)).card +
            ((S.biUnion R).filter (fun v => Odd (S.filter (fun i => v ∈ R i)).card)).card := by
        rw [sum_add_distrib, ← card_filter]
  omega

#print axioms odd_neighbors

end XorExpansion
