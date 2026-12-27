import PortStars.Seats
import SixBlocks.OneConflict

/-!
# Arbitrarily many prescribed links

A selected city can take red degree zero or four. Give each nonempty
part two exits and two more for each selected city in the part.
For the whole block the sum of these requirements must be exact.
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

open Chip
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S U : Finset V} {x : E → Bool}
    {F : Finset (Finset (Chip V E))} {a : Finset (Chip V E)} {v : V} {t : Chip V E}

/-- Count exits in the full graph, including links at the block boundary. -/
structure PortReserve (g : E → V × V) (S U : Finset V) : Prop where
  subset : U ⊆ S
  size : (border g S).card ≤ 2 * U.card + 2
  cuts : ∀ A ⊆ S, A.Nonempty → 2 * (A ∩ U).card + 2 ≤ (border g A).card

private theorem PortReserve.mixed_sum (hr : PortReserve g S U) (h : Islands adjacent (board g S x) F) :
    let R := U.filter fun v => side F v ≠ 0
    2 * (U.card : ℤ) + 2 * (mixedSets S F).card ≤
      2 * (R.card : ℤ) + ∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ) := by
  let R := U.filter fun v => side F v ≠ 0
  let H := mixedSets S F
  let W (a : Finset (Chip V E)) := mixedCities S a ∩ U
  have hsub : U ⊆ R ∪ H.biUnion W := by
    intro v hv
    by_cases hz : side F v = 0
    · obtain ⟨a,ha,hv'⟩ := mixed_of_zero h (hr.subset hv) hz
      have ha' : a ∈ H := mem_filter.mpr ⟨ha,v,hv'⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha',mem_inter.mpr ⟨hv',hv⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,hz⟩)
  have hc : U.card ≤ R.card + ∑ a ∈ H, (W a).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hh (a) (ha : a ∈ H) :
      2 * (W a).card + 2 ≤ (border g (mixedCities S a)).card :=
    hr.cuts _ (filter_subset _ _) (mem_filter.mp ha).2
  have hi := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi
  change 2 * (U.card : ℤ) + 2 * H.card ≤ 2 * (R.card : ℤ) + _
  rw [← Nat.cast_sum]
  change 2 * (U.card : ℤ) + 2 * H.card ≤ 2 * (R.card : ℤ) +
    ((∑ a ∈ H, (border g (mixedCities S a)).card : ℕ) : ℤ)
  omega

/-- Every even prescription extends with degree two outside a specified reserve.
Only the degrees inside the block need to be four. -/
theorem PortReserve.extend (hr : PortReserve g S U)
    (hd : ∀ v ∈ S, (star g v).card = 4) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    ∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, Even (star g v ∩ color y true).card ∧
        (v ∉ U → (star g v ∩ color y true).card = 2) := by
  apply even_at_selected (U := U)
  apply Room.partners flexible_symm
  by_contra h
  obtain ⟨F,hf,hb,hm⟩ := largest_violation h
  have hk : (board g S x).card + 2 ≤ islandCost F := by
    have := board_even hl hx
    have := hf.even
    omega
  have hs := seat_bound hd hl hf.ordinary hk (seat_saving hf hm hr.subset)
  have hc := hr.mixed_sum hf.ordinary
  have := nonnegative_faults g S x F
  have := hr.size
  dsimp only at hc
  omega

#print axioms PortReserve.extend

end
end RailBridge.SixBlock
