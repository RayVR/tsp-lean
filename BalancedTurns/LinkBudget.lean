import BalancedTurns.Link

/-!
# The four links pay for the missing color

The two specified links agree at most 520 times in 1200 samples.
The four links can pay for 796 repairs on the same scale.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype J]
    {g : E → Option V × Option V} {a b : E} {m : ℕ} {x : J → E → Bool}

open scoped Classical

theorem root_budget (hg : Quartic g) (r : V) (ha : a ∈ star g none) (hb : b ∈ star g none)
    (hJ : Fintype.card J = 1200*m)
    (hs : 680*m ≤ ∑ j, jump (x j a) (x j b))
    (hp : ∀ P, (∑ j, pairCost (interior g r) (x j) P) ≤ 199*m*P.card) (P : Finset E) :
    ∑ j, pairCost g (x j) P ≤ 199*m*P.card := by
  have h := sum_le_sum (s := univ) fun j _ => root_cost hg r (x j) ha hb P
  have hc := hp (P \ star g none)
  rw [sum_add_distrib,sum_add_distrib] at h
  by_cases hu : star g none ⊆ P
  · simp only [if_pos hu,sum_const,card_univ,hJ,smul_eq_mul,mul_one] at h
    have := card_sdiff_add_card_eq_card hu
    rw [hg.degree] at this
    rw [← this,Nat.mul_add]
    omega
  simp only [if_neg hu,sum_const_zero,add_zero] at h
  exact h.trans (hc.trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)))

#print axioms root_budget


end
end RailBridge.FactorSwap
