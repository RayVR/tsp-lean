import CubicLinks.Sides

/-!
# A reserve for repeated joins

For each factor with the matching, eight exits suffice.
For the other three factors, test the partition bound
after protection of four arbitrary links.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

theorem EightExits.reserve [Nonempty V] (hc : EightExits g k) (hg : Quartic g)
    (hs : ∀ Z : Finset E, (edges k 0 ∩ Z).card ≤ 4 → Shares g k Z) :
    Reserve g k := by
  intro Y _ P f hf
  obtain ⟨Z,hsz,hz⟩ := exists_subset_card_eq (min_le_right 4 P.card)
  have hh := hs Z ((card_le_card inter_subset_right).trans (hz.le.trans (min_le_left _ _)))
  have hall := connected_of_four_cuts hg.cuts
  have h : 2 * (∑ i, deficit (f i)) ≤ (P \ Z).card := by
    refine le_trans ?_ (hh.budget hall hc (fun _ =>
      (card_le_card inter_subset_right).trans (hz.le.trans (min_le_left _ _))) P)
    exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => labels_le_repair_rank hall (f i) (hf i))
  have hn := card_sdiff_add_card_inter P Z
  rw [inter_eq_right.mpr hsz] at hn
  omega

/-- No cut property of the cubic graph without the matching is necessary. -/
theorem eight_twelve [Nonempty V] (hg : Quartic g) (hc : EightExits g k)
    (hw : ∀ j, ∀ u : V → Bool, PathSubtour.Nonconstant u →
      (∀ e ∈ color (cut k j) false, u (g e).1 = u (g e).2) →
      12 ≤ (edges k 0 ∩ changes g u).card) : Reserve g k :=
  hc.reserve hg (fun _ hz => Shares.of_twelve (connected_of_four_cuts hg.cuts) hw (by omega))

open FactorSwap

/-- Each pair needs a Hamiltonian cycle on one side.
The other side can have any number of cycles of length ten or more. -/
theorem alternating_reserve [Nonempty V] {b : V → Bool}
    (hp : Proper g k) (hb : ∀ e, k e = 0 ↔ b (g e).1 ≠ b (g e).2)
    (hi : ∀ a f, Mixed b f a → 3 ≤ (inside g (block b a) ∩ changes g f).card)
    (hc : ∀ j, ∃ a : Bool, (block b a).Nonempty ∧
      Joins g (color (cut k j) false) (block b a) ∧
      ∀ S : Finset V, S.Nonempty → S ⊆ block b (!a) → Closed g (color (cut k j) false) S →
        10 ≤ S.card) : Quartic g ∧ Reserve g k := by
  have hs (Z : Finset E) (hz : (edges k 0 ∩ Z).card ≤ 4) : Shares g k Z := by
    apply Shares.one_side hp hb
    intro j
    obtain ⟨a,ha,hb',hs'⟩ := hc j
    exact ⟨a,ha,hb',fun S hS ht h => le_trans (by omega : 6 + _ ≤ 10) (hs' S hS ht h)⟩
  have hg := (hs ∅ (by simp)).quartic hp hb hi
  exact ⟨hg,(eight_of_sides hp hb hi hg).reserve hg hs⟩

#print axioms eight_twelve
#print axioms alternating_reserve

end
end RailBridge.CubicLinks
