import InternalCutLoss
import InternalAvoidance

/-!
# Minimum cut sizes in a smallest violation

The proof tests the numbers of exterior edges at the vertices of the shore.
Only components with at most half of the vertices contribute to the estimate.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private theorem local_score (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w)
    (hu : U ≠ univ) (hd : (border g U).card < width U.card)
    (hp : ∀ B : Finset V, B.Nonempty → B ⊂ U → width B.card ≤ (border g B).card)
    (ha : A ⊆ U) :
    smallCost U.card A.card * mass w (fun X => A ∈ (clusters g X U).parts) ≤
      (points U.card (border g U).card A.card
        (∑ v ∈ A, (border g U ∩ border g {v}).card) : ℝ) / 8192 := by
  rw [ports_sum U ha]
  by_cases hj : A.Nonempty ∧ Joins g univ A
  · have hn := card_pos.mpr hj.1
    by_cases hk : 2 * A.card ≤ U.card
    · have hs : A ⊂ U := ⟨ha, fun h => by have := card_le_card h; omega⟩
      exact score_cast hn hk (deletion_loss hg hu hd hp hs hj.1 hj.2) (local_avoid hw hg hr)
    · rw [show smallCost U.card A.card = 0 by
        unfold smallCost
        split_ifs <;> first | rfl | omega, zero_mul]
      positivity
  rw [absent_part w hj, mul_zero]
  positivity

theorem reduced_width (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w)
    (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) (hk : U.card ≤ 8) :
    width U.card ≤ (border g U).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨h6, he⟩ := hg U hn hu
    have hpos := card_pos.mpr hn
    by_cases h2 : U.card = 2
    · simpa [h2, width] using pair_width hw hg hr h2 hu
    by_cases h1 : U.card = 1
    · simpa [h1, width] using h6
    have h3 : 3 ≤ U.card := by omega
    by_contra! hd
    have hlt : (border g U).card < 10 := hd.trans_le (width_ten _)
    have h68 : (border g U).card = 6 ∨ (border g U).card = 8 := by
      obtain ⟨j,hj⟩ := he
      omega
    have hp : ∀ B : Finset V, B.Nonempty → B ⊂ U → width B.card ≤ (border g B).card :=
      fun B hn' hb => ih B hb hn'
        (fun h => hu (eq_univ_of_forall fun v => hb.1 (by simp [h])))
        ((card_le_card hb.1).trans hk)
    let f := fun v : V => (border g U ∩ border g {v}).card
    have hf : ∑ v ∈ U, f v = (border g U).card := by
      simpa [f] using ports_sum (g := g) U (Subset.refl U)
    have hsum := points_bound U f rfl h3 hk h68 hd hf
    let s := ∑ A ∈ U.powerset, points U.card (border g U).card A.card (∑ v ∈ A, f v)
    have hreal : 6 * (s:ℝ) ≤ 8192 * ((U.card:ℝ) - 1) := by
      have hnat : 6 * s ≤ 8192 * (U.card - 1) := hsum
      have hc := Nat.cast_le (α := ℝ) |>.mpr hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos] at hc
      norm_num at hc
      exact hc
    have hcost : excess g w U ≤ (s:ℝ) / 8192 := by
      refine (excess_local hw U).trans ?_
      unfold s
      rw [Nat.cast_sum, Finset.sum_div]
      exact sum_le_sum fun A ha => local_score hw hg hr hu hd hp (mem_powerset.mp ha)
    have hbad := hr U (by omega) (narrow_join hg hu (by omega))
    linarith


end
end RailBridge.Uniform
