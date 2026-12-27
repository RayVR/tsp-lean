import TurnMix.Tours
import ShoreSums.TwoThresholds

/-!
# One unit for each large free part after the first

Merge the six labels at thresholds six and two.
Retain the number of large parts until the sum over all colorings.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {f : V → Finset V} {t : ℕ}

theorem ten_regions (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (hs : Separated (large g D) (labels g D k) t f)
    (ht : 2 ≤ t) (ht' : t ≤ 6) :
    let L := large g D
    10 * (L.image f).card ≤ 10 + ∑ v ∈ Lᶜ, sideCost t (portsTo g L v).card := by
  have h₀ (A : Finset V) (ha : 4 ≤ A.card) (hb : 4 ≤ Aᶜ.card) : 10 ≤ (border g A).card :=
    shore_bound hw (by decide : 1 ≤ 4) ha (by simpa using hb)
  have h := hs.region_lower h₀ ht' (fun _ => ∅) (by simp)
  simp only [union_empty] at h
  exact h.trans (Nat.add_le_add_left ((region_total hs hp hl ht ht').trans
    (reach_bound hg hl _ _)) _)

theorem ten_labels (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (D : Finset E) :
    let L := large g D
    10 * (∑ i : Duo, (hits g D (factor k i)).card) ≤
      30 * largeCount g D + 30 + ∑ v ∈ Lᶜ, extra (portsTo g L v).card := by
  intro L
  obtain ⟨a,d,ha,hd,hm⟩ := two_thresholds g D k
  have h₆ := ten_regions hg hp hl hw ha (by decide) le_rfl
  have h₂ := ten_regions hg hp hl hw hd le_rfl (by decide)
  have he : ∑ v ∈ Lᶜ, extra (portsTo g L v).card =
      2 * (∑ v ∈ Lᶜ, sideCost 6 (portsTo g L v).card) +
      ∑ v ∈ Lᶜ, sideCost 2 (portsTo g L v).card := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h := ports_le hg L v
    unfold extra sideCost
    split_ifs <;> omega
  rw [he]
  simp only [metCount,label_hits] at hm
  unfold L
  omega

theorem ten_labels_rows (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (hG : Girth g 6) (D : Finset E) :
    120 * rowCount g D k ≤ 360 * largeCount g D + 360 +
      ∑ v ∈ (large g D)ᶜ, lightFee g D k v := by
  have ht := ten_labels hg hp hl hw D
  have hs := row_balance hl hG hp D
  simp only [lightFee,sum_add_distrib,← mul_sum] at hs ⊢
  unfold rowCount
  omega

#print axioms ten_labels_rows

end
end RailBridge.FactorSwap
