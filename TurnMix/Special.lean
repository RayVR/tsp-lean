import TurnMix.Border
import ShoreSums.Level

/-!
# Cost of any one factor pair

Count the components of the two colors on the large parts together.
The estimate applies to a specified pair. No average over colorings enters it.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

/-- A common cut threshold for the large parts gives a charge for one pair. -/
theorem forced_pair [Nonempty V] {n t : ℕ} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : Girth g n) (hX : Two g X) (ht : t ≤ 2*n)
    (hw : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (univ \ A).card → t ≤ (border g A).card)
    (D : Finset E) :
    2*n * ((clusters g (X ∪ D) univ).parts.card +
      (clusters g ((univ \ X) ∪ D) univ).parts.card) ≤
    (4*n-t) * largeCount g D + t + 4 * (large g D)ᶜ.card := by
  let L := large g D
  have h₁ := factor_contacts hG hX D L
  have h₂ := factor_contacts hG (hX.other hg hl) D L
  have hb : (X ∩ border g L).card + ((univ \ X) ∩ border g L).card = (border g L).card := by
    rw [inter_comm,show (univ \ X) ∩ border g L = border g L \ X by ext; simp; tauto]
    exact card_inter_add_card_sdiff _ _
  have hq := restricted_pair (connected_of_four_cuts hg.cuts) D X L
  have he := large_exits hw D
  have hn : (clusters g D L).parts.card = largeCount g D := by
    rw [large_parts]
    rfl
  have hle := clusters_mono (g := g) (U := L) (subset_univ D)
  have hprice := Nat.mul_le_mul_left (2*n) hq
  have hh := Nat.mul_le_mul_left (2*n-t) hle
  have hq' : 2*n * (clusters g univ L).parts.card =
      (2*n-t) * (clusters g univ L).parts.card + t * (clusters g univ L).parts.card := by
    rw [← Nat.add_mul,Nat.sub_add_cancel ht]
  rw [Nat.mul_add,← hn,show 4*n-t = 2*n + (2*n-t) by omega,Nat.add_mul]
  rw [Nat.mul_add,Nat.mul_add,hq'] at hprice
  unfold L at *
  omega

/-- Six or more cities per cycle and ten exits give a charge of
seven sixths per large part and one third per other city. -/
theorem forced_price [Nonempty V] (hg : Quartic g) (hw : Ten.CutBound g)
    (hG : Girth g 6) (hX : Two g X) (hr : R ∈ (clusters g D univ).parts) :
    pairExcess g D X ≤ ∑ A ∈ (clusters g D univ).parts.erase R,
      (if 4 ≤ A.card then (7:ℝ)/6 else A.card/3) := by
  have h := forced_pair (t := 10) hg (hG.loopless (by decide)) hG hX (by decide)
    (fun _ ha hb => shore_bound hw (by decide : 1 ≤ 4) ha hb) D
  let P := (clusters g D univ).parts
  let w (A : Finset V) := if 4 ≤ A.card then (7:ℝ)/6 else A.card/3
  have hs : ∑ A ∈ P, w A = (largeCount g D : ℝ) * (7/6) + (large g D)ᶜ.card/3 := by
    have he : (largeCount g D : ℝ) * (7/6) = ∑ A ∈ P, if 4 ≤ A.card then (7:ℝ)/6 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    rw [he,← outside_sum,Nat.cast_sum,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    unfold w outsideSize
    split <;> simp
  have hh : w R ≤ 7/6 := by
    unfold w
    split
    · exact le_rfl
    have hR : (R.card : ℝ) ≤ 3 := by exact_mod_cast (show R.card ≤ 3 by omega)
    linarith
  rw [← add_sum_erase _ w hr] at hs
  have ht : 12 * (((clusters g (X ∪ D) univ).parts.card : ℝ) +
      (clusters g ((univ \ X) ∪ D) univ).parts.card) ≤
      14 * (largeCount g D : ℝ) + 10 + 4 * (large g D)ᶜ.card := by
    norm_num at h
    exact_mod_cast h
  change pairExcess g D X ≤ ∑ A ∈ P.erase R, w A
  unfold pairExcess
  linarith only [hs,hh,ht]

#print axioms forced_pair
#print axioms forced_price

end
end RailBridge.FactorSwap
