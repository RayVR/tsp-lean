import CubicLinks.Sharing
import CubicLinks.Price

/-!
# Test the three cycle quotients on their own

In each quotient six spanning trees suffice. The choices
of trees can differ in the three tests.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

theorem Shares.of_six (h : ∀ j, ∀ f : V → V,
    (∀ e ∈ color (cut k j) false, f (g e).1 = f (g e).2) →
      6 * ((univ.image f).card - 1) ≤ ((edges k 0 \ Z) ∩ changes g f).card) :
    Shares g k Z := by
  intro f hf
  let A := (edges k 0 \ Z) ∩ univ.biUnion (fun j => changes g (f j))
  have hs (j) : 6 * ((univ.image (f j)).card - 1) ≤ A.card := by
    refine (h j _ (hf j)).trans (card_le_card (inter_subset_inter Subset.rfl ?_))
    exact fun _ he => mem_biUnion.mpr ⟨j,mem_univ _,he⟩
  have he := sum_le_sum (s := univ) fun j _ => hs j
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  change _ ≤ A.card
  omega

/-- Twelve exits before protection suffice in each cycle
quotient. Each quotient can spare six links. -/
theorem Shares.of_twelve [Nonempty V] (hg : Connected g univ)
    (hw : ∀ j, ∀ u : V → Bool, PathSubtour.Nonconstant u →
      (∀ e ∈ color (cut k j) false, u (g e).1 = u (g e).2) →
      12 ≤ (edges k 0 ∩ changes g u).card)
    (hz : (edges k 0 ∩ Z).card ≤ 6) : Shares g k Z := by
  apply Shares.of_six
  intro j f hf
  have h := price_of_width (X := color (cut k j) false) (H := edges k 0)
    (Z := Z) (t := 6) (D := ∅) hg
    (fun u hn hh => (hw j u hn hh).trans (Nat.le_add_right _ _))
    (by simpa using hz) (changes g f)
  rw [show edges k 0 ∩ (changes g f \ Z) = (edges k 0 \ Z) ∩ changes g f by
    ext; simp; tauto] at h
  refine le_trans (Nat.mul_le_mul_left _ (labels_le_repair_rank hg f ?_)) h
  intro e he
  exact he.elim (hf e) (fun hn => of_not_not fun ha => hn (mem_filter.mpr ⟨mem_univ _,ha⟩))

variable {I : Type} [DecidableEq I] {l : V → I}

theorem SixAcross.shares (hs : SixAcross g k Z) (h : Blocks g k l) : Shares g k Z := by
  apply Shares.of_six
  intro j f hf
  have hw (e) (he : k e ≠ 0) : f (g e).1 = f (g e).2 :=
    h.constant hf (of_not_not (mt (h.link e).mpr he))
  refine (hs f hw).trans (card_le_card ?_)
  intro e ht
  obtain ⟨ha,hz⟩ := mem_sdiff.mp ht
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    of_not_not (mt (hw e) (mem_filter.mp ha).2)⟩,hz⟩,ha⟩

#print axioms Shares.of_twelve
#print axioms SixAcross.shares

end
end RailBridge.CubicLinks
