import ShoreSums.Boundaries
import FactorSwaps.SixAverage
import FactorContacts.Rows

/-!
# The two thresholds for a charge of ten

At the first threshold merge groups with three common labels.
At the second threshold one common label suffices.
The two charges at an outside vertex sum to the incidence bound
from the proof by differences of sets.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

private theorem label_hits (g : E → V × V) (D : Finset E) (k : E → Fin 4) (i : Duo) :
    (large g D).image (labels g D k i) = hits g D (factor k i) := by
  ext A
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨cell_mem _ _ _,⟨v,mem_inter.mpr ⟨mem_cell _ _ _,hv⟩⟩⟩
  intro h
  obtain ⟨ha,v,hv⟩ := mem_filter.mp h
  exact mem_image.mpr
    ⟨v,(mem_inter.mp hv).2,(clusters g _ univ).part_eq_of_mem ha (mem_inter.mp hv).1⟩

theorem two_thresholds (g : E → V × V) (D : Finset E) (k : E → Fin 4) :
    let L := large g D
    let l := labels g D k
    ∃ a d, Separated L l 6 a ∧ Separated L l 2 d ∧
      metCount g D k ≤ 3 * largeCount g D + 2 * (L.image a).card + (L.image d).card := by
  intro L l
  obtain ⟨a,ha,ha'⟩ := separate L l 6 (cell g D)
  obtain ⟨d,hd,hd'⟩ := separate L l 2 a
  refine ⟨a,d,ha,hd,?_⟩
  have h1 : labelCount L l (cell g D) ≤ 6 * largeCount g D := initial_bill g D k
  have h2 : metCount g D k ≤ labelCount L l d := final_bill _ _ _
  have h3 : (L.image (cell g D)).card = largeCount g D := large_image g D
  omega

theorem ShoreSum.ten_hits (hw : ShoreSum g 1999 200) (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (D : Finset E) :
    let L := large g D
    1999 * (∑ i : Duo, (hits g D (factor k i)).card) ≤
      11994 + 600 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card)
      + 200 * (∑ v ∈ Lᶜ, extra (portsTo g L v).card) + 6 * Lᶜ.card := by
  intro L
  obtain ⟨a,d,ha,hd,hm⟩ := two_thresholds g D k
  have h₆ := hw.outside ha hg hp hl (by decide) le_rfl
  have h₂ := hw.outside hd hg hp hl le_rfl (by decide)
  have h₀ := hw.free D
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

/-- Each additional outside vertex costs six units before the change of scale. -/
theorem ShoreSum.ten_rows (hw : ShoreSum g 1999 200) (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6) (D : Finset E) :
    1999 * 120 * rowCount g D k ≤
      1999 * 720 + 2000 * (36 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card,
        (border g A).card) + ∑ v ∈ (large g D)ᶜ, lightFee g D k v) + 720 * (large g D)ᶜ.card := by
  have ht := hw.ten_hits hg hp hl D
  have hs := row_balance hl hG hp D
  simp only [lightFee,sum_add_distrib,← mul_sum] at hs ⊢
  unfold rowCount
  omega

#print axioms ShoreSum.ten_hits

end
end RailBridge.FactorSwap
