import FactorSwaps.Marks
import FactorSwaps.Frequency

/-!
# Vertex weights from a uniform proper coloring

A vertex contributes one tenth on a ten-cycle and one twelfth on each
longer cycle. The two-thirds bound applies separately to both factors.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}
    {k : E → Fin 4}

open CycleMixture
open scoped Classical

theorem Two.other (hx : Two g X) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Two g (univ \ X) := by
  intro q
  have h := sum_sdiff (subset_univ X) (f := fun e => q (g e).1 + q (g e).2)
  rw [hx,hg.regular hl] at h
  exact Nat.add_right_cancel (h.trans (show 4 * ∑ v, q v = 2 * ∑ v, q v + 2 * ∑ v, q v by omega))

theorem first_even (hp : Proper g k) : EvenParts g (firstPair k) := by
  intro f hf
  exact hp.even 0 f fun e he => hf e (first_iff.mpr (.inl (mem_filter.mp he).2))

theorem other_even (hp : Proper g k) : EvenParts g (univ \ firstPair k) := by
  intro f hf
  refine hp.even 2 f fun e he => hf e ?_
  simp [(mem_filter.mp he).2]

def weight (g : E → V × V) (X : Finset E) (v : V) : ℝ :=
  1/12 + short g 10 v X / 60

theorem weight_lower (g : E → V × V) (X : Finset E) (v : V) :
    1/12 ≤ weight g X v := by
  unfold weight short
  split <;> norm_num

theorem Girth.cover (hg : Girth g 10) (hx : Two g X) (he : EvenParts g X) :
    Covers g X (weight g X) := by
  have hp (v : V) := weight_lower g X v
  refine ⟨fun v => le_trans (by norm_num) (hp v),fun A ha => ?_⟩
  have hc : Closed g X A := by
    have hd := (mem_clusters.mp ha).2.2.2
    rw [across_full] at hd
    exact fun e hj => by_contra fun hn => disjoint_left.mp hd hj (mem_border.mpr hn)
  have h10 := hg.lower hx ((clusters g X univ).nonempty_of_mem_parts ha) hc
  obtain ⟨j,hj⟩ := hc.even he
  by_cases h : A.card ≤ 10
  · have hA : A.card = 10 := by omega
    have hw (v) (hv : v ∈ A) : weight g X v = 1/10 := by
      have hh : cell g X v = A := (clusters g X univ).part_eq_of_mem ha hv
      unfold weight short
      rw [hh,if_pos h]
      norm_num
    rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,hA]
    norm_num
  have h12 : (12:ℝ) ≤ A.card := by exact_mod_cast (show 12 ≤ A.card by omega)
  refine le_trans ?_ (sum_le_sum (s := A) fun v _ => hp v)
  rw [sum_const,nsmul_eq_mul]
  linarith

theorem Girth.mean_weight (hg : Girth g 10) (hl : ∀ e, (g e).1 ≠ (g e).2)
    [Nonempty (Coloring g)] (v : V) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
      (weight g (firstPair k.val) v + weight g (univ \ firstPair k.val) v) ≤ 17/90 := by
  have hc : 0 < (Fintype.card (Coloring g) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← mul_sum,inv_mul_le_iff₀ hc]
  simp only [weight,sum_add_distrib,← sum_div,other_sum,sum_const,nsmul_eq_mul,card_univ]
  linarith only [hg.frequency (by decide) hl v]

#print axioms Girth.cover
#print axioms Girth.mean_weight

end
end RailBridge.FactorSwap
