import ShoreSums.Boundaries

/-!
# A boundary sum at nine exits

Keep the two counts of the last boundary separate. The weights
seventeen and fifteen give the same maximum at one and two contacts.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

def nineCost (p h : ℕ) := 16 * (2 * sideCost 6 p + sideCost 4 p + sideCost 3 p) +
  17 * sideCost 2 p + 15 * lowCost p h

theorem ShoreSum.nine_hits (hw : ShoreSum g 108 12) (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (D : Finset E) :
    let L := large g D
    1440 * metCount g D k ≤ 8640 + 480 *
      (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card) +
        5 * (∑ v ∈ Lᶜ, nineCost (portsTo g L v).card (portsTo g (near g L 2) v).card)
        + 80 * Lᶜ.card := by
  intro L
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ht⟩ := four_thresholds g D k
  have h₀ := hw.free D
  have h₆ := hw.outside ha hg hp hl (by decide) le_rfl
  have h₄ := hw.outside hb hg hp hl (by decide) (by decide)
  have h₃ := hw.outside hc hg hp hl (by decide) (by decide)
  have h₂ := hw.regions hd hp hl le_rfl (by decide)
  have h₁ := reach_bound hg hl L 2
  have h := low_bound hl L
  simp only [nineCost,sum_add_distrib,← mul_sum]
  unfold L at *
  omega

#print axioms ShoreSum.nine_hits

end
end RailBridge.FactorSwap
