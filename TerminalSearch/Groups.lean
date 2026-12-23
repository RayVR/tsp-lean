import TerminalSearch.Walk
import Prescribed.Separators
import ManyPairs.Length

/-!
# The components of the edges outside the paid subgraph
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

def paidGraph (g : E → V × V) (S : Finset V) :
    {e : E // e ∈ inside g S} → S × S := fun e =>
  (⟨(g e.val).1, (mem_inside.mp e.property).1⟩,
    ⟨(g e.val).2, (mem_inside.mp e.property).2⟩)

omit [Fintype V] in
theorem paid_star_image (S : Finset V) (v : S) :
    (star (paidGraph g S) v).image Subtype.val = star g v.val ∩ inside g S := by
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact mem_inter.mpr ⟨by simpa [paidGraph, star, Subtype.ext_iff] using hd, d.property⟩
  · intro he
    obtain ⟨hes, heI⟩ := mem_inter.mp he
    exact mem_image.mpr
      ⟨⟨e, heI⟩, by simpa [paidGraph, star, Subtype.ext_iff] using hes, rfl⟩

omit [Fintype V] in
theorem paid_degree (S : Finset V) (v : S) :
    (star (paidGraph g S) v).card = (star g v.val ∩ inside g S).card := by
  rw [← paid_star_image (g := g) S v, card_image_of_injective _ Subtype.val_injective]

variable {S : Finset V} {I : Finset S}

private theorem outside_ends {W : Finset V}
    (hW : W ∈ (clusters g (inside g S)ᶜ univ).parts) {e : E}
    (he : e ∈ (inside g S)ᶜ) : (g e).1 ∈ W ↔ (g e).2 ∈ W := by
  exact of_not_not fun hn => disjoint_left.mp (mem_clusters.mp hW).2.2.2 he
    (mem_across.mpr ⟨mem_univ _,mem_univ _,hn⟩)

private theorem group_exit {W : Finset V}
    (hW : W ∈ (clusters g (inside g S)ᶜ univ).parts) :
    border g (W \ S) ⊆ border g S ∩ inside g W := by
  intro e he
  simp only [mem_border,mem_sdiff] at he
  have h : e ∈ (inside g S)ᶜ := by
    simp only [mem_compl,mem_inside]
    tauto
  have ht := outside_ends hW h
  simp only [mem_inter,mem_border,mem_inside]
  tauto

/-- Each group of terminals contains a nonempty free set. The cuts of these
free sets are disjoint and lie in the boundary of the paid set. -/
theorem group_count (hg : Quartic g) (hn : S.Nonempty) (L : Finset (Finset V))
    (hL : L ⊆ (clusters g (inside g S)ᶜ univ).parts)
    (hF : ∀ W ∈ L, (W \ S).Nonempty) :
    4 * L.card ≤ (border g S).card := by
  let b := fun W => border g (W \ S)
  have hd : (L : Set (Finset V)).PairwiseDisjoint b := by
    intro W hW U hU hne
    refine disjoint_left.mpr ?_
    intro a ha ha'
    have hm := (mem_inside.mp (mem_inter.mp (group_exit (hL hW) ha)).2).1
    have hm' := (mem_inside.mp (mem_inter.mp (group_exit (hL hU) ha')).2).1
    exact disjoint_left.mp ((clusters g (inside g S)ᶜ univ).disjoint (hL hW) (hL hU) hne) hm hm'
  calc
    4 * L.card = ∑ _W ∈ L, 4 := by simp [mul_comm]
    _ ≤ ∑ W ∈ L, (b W).card := by
      apply sum_le_sum
      intro W hw
      obtain ⟨v,hv⟩ := hF W hw
      obtain ⟨x,hx⟩ := hn
      unfold b
      rw [card_border_boundary]
      exact hg.cuts _ ⟨v,x,by simp [hv,show x ∉ W \ S by simp [hx]]⟩
    _ = (L.biUnion b).card := (card_biUnion hd).symm
    _ ≤ (border g S).card := card_le_card (biUnion_subset.mpr fun W hW =>
      (group_exit (hL hW)).trans inter_subset_left)

#print axioms group_count

/-- The internal vertices have no edge to a free vertex.
The map identifies terminals in the same component of the exterior. -/
theorem group_terminals (hg : Quartic g) (hS : S.Nonempty)
    (hI : ∀ i : S, i ∈ I ↔ star g i.val ⊆ inside g S) :
    let π := fun x : S => (clusters g (inside g S)ᶜ univ).part x.val
    (∀ i ∈ I, ∀ v : S, π v = π i → v = i) ∧ 4 * (Iᶜ.image π).card ≤ (border g S).card := by
  intro π
  let L := clusters g (inside g S)ᶜ univ
  have hw (v : S) : π v ∈ L.parts := L.part_mem.mpr (mem_univ _)
  have hv (v : S) : v.val ∈ π v := L.mem_part (mem_univ _)
  constructor
  · intro i hi v he
    have hmem : v.val ∈ π i := he ▸ hv v
    have hf := (mem_part.mp hmem).2.2 (fun x => decide (x = i.val)) (by
      intro e he'
      exact of_not_not fun hn => mem_compl.mp (mem_inter.mp he').1
        ((hI i).mp hi (mem_filter.mpr ⟨mem_univ _,hn⟩)))
    exact Subtype.ext (by simpa using hf)
  refine group_count hg hS _ ?_ ?_
  · intro W hW
    obtain ⟨v,_,rfl⟩ := mem_image.mp hW
    exact hw v
  intro W hW
  obtain ⟨v,hn,rfl⟩ := mem_image.mp hW
  have hn' : ¬ star g v.val ⊆ inside g S := fun hs => mem_compl.mp hn ((hI v).mpr hs)
  obtain ⟨e,he,hna⟩ := not_subset.mp hn'
  have hboth := outside_ends (hw v) (mem_compl.mpr hna)
  have hend : (g e).1 ∈ π v ∧ (g e).2 ∈ π v := by
    rcases (star_ends.mp he).2 with h|h
    · exact ⟨h.symm ▸ hv v,hboth.mp (h.symm ▸ hv v)⟩
    exact ⟨hboth.mpr (h.symm ▸ hv v),h.symm ▸ hv v⟩
  by_cases h : (g e).1 ∈ S
  · exact ⟨_,mem_sdiff.mpr ⟨hend.2,fun h' => hna (mem_inside.mpr ⟨h,h'⟩)⟩⟩
  exact ⟨_,mem_sdiff.mpr ⟨hend.1,h⟩⟩

omit [Fintype V] in
/-- Each terminal has at most one exit. This follows from the minimum cut
of the paid graph. -/
theorem terminal_exits [Nontrivial S] (hg : Quartic g)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary (paidGraph g S) f)
    (hI : ∀ i : S, i ∈ I ↔ star g i.val ⊆ inside g S) :
    (border g S).card + I.card ≤ S.card := by
  let R := fun i : S => star g i.val \ inside g S
  have hB : border g S ⊆ Iᶜ.biUnion R := by
    intro e he
    obtain ⟨i,hi,hstar⟩ := mem_biUnion.mp (border_contacts g S he)
    have hout : e ∉ inside g S := by
      intro h
      exact mem_border.mp he (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_compl.mpr fun h => hout ((hI _).mp h hstar),
      mem_sdiff.mpr ⟨hstar,hout⟩⟩
  have he : (border g S).card ≤ Iᶜ.card := by
    refine (card_le_card hB).trans (card_biUnion_le.trans ?_)
    calc
      ∑ i ∈ Iᶜ, (R i).card ≤ ∑ _i ∈ Iᶜ, 1 := by
        apply sum_le_sum
        intro i _
        have h := star_lower hc i
        rw [paid_degree] at h
        have hsum := card_sdiff_add_card_inter (star g i.val) (inside g S)
        rw [hg.degree] at hsum
        unfold R
        omega
      _ = Iᶜ.card := by simp
  have := card_add_card_compl I
  rw [Fintype.card_coe] at this
  omega

#print axioms terminal_exits
#print axioms group_terminals


/-- Each exterior edge out of S costs one unit. Each group costs four units.
Each vertex with no exit costs two, plus its possible loss at a small cut. -/
def paidCharge (g : E → V × V) (S : Finset V) : ℕ :=
  let I := univ.filter fun i : S => star g i.val ⊆ inside g S
  let π := fun i : S => (clusters g (inside g S)ᶜ univ).part i.val
  (border g S).card + 4 * (Iᶜ.image π).card + 2 * I.card + cutLoss (paidGraph g S) I

/-- If the paid graph passes both cut tests, each paid vertex costs at most two units
on average. -/
theorem paidCharge_le (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hn : 1 < S.card)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary (paidGraph g S) f)
    (h3 : ∀ f, boundary (paidGraph g S) f = 3 → ∀ v : S,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star (paidGraph g S) v,
        jump (f (paidGraph g S e).1) (f (paidGraph g S e).2)) :
    paidCharge g S ≤ 2 * S.card := by
  letI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  let I := univ.filter fun i : S => star g i.val ⊆ inside g S
  have hI (i : S) : i ∈ I ↔ star g i.val ⊆ inside g S := by simp [I]
  have hd (i) (hi : i ∈ I) : (star (paidGraph g S) i).card = 4 := by
    rw [paid_degree,inter_eq_left.mpr ((hI i).mp hi),hg.degree]
  have hloop (e : {e : E // e ∈ inside g S}) :
      (paidGraph g S e).1 ≠ (paidGraph g S e).2 :=
    fun he => hl e.val (congrArg Subtype.val he)
  have hloss := cutLoss_zero hloop hc h3 I hd
  have hterm := terminal_exits hg hc hI
  have hfree := (group_terminals hg (card_pos.mp (show 0 < S.card by omega)) hI).2
  unfold paidCharge
  dsimp only
  rw [hloss]
  unfold I at hterm hfree
  omega

#print axioms paidCharge_le

end
end RailBridge.Paired
