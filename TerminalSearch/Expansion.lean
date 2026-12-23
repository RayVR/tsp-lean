import TerminalSearch.Groups
import CycleMidpoint.Contacts

/-!
# Delete an even set in the paid subgraph
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

omit [Fintype V] in
theorem lift_even {S : Finset V} {Z : Finset {e : E // e ∈ inside g S}}
    (hz : EvenState (paidGraph g S) Z) :
    EvenState g (Z.image Subtype.val) := by
  intro f
  rw [sum_image Subtype.val_injective.injOn]
  let q : S → ZMod 2 := fun v => f v.val
  simpa [paidGraph, q] using hz q

theorem even_compl_of_even (hg : Quartic g) {Z : Finset E} (hz : EvenState g Z) :
    EvenState g Zᶜ := by
  intro f
  have hall := CycleMidpoint.quartic_even hg f
  have hsum := sum_add_sum_compl Z (fun e => f (g e).1 + f (g e).2)
  rw [hz f, zero_add] at hsum
  exact hsum.trans hall

variable {S : Finset V}

omit [Fintype V] in
theorem paid_counts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset V) :
    2 * (inside g S).card + (border g S).card = 4 * S.card := by
  have he : contacts g S = inside g S ∪ border g S := by
    ext e
    simp only [mem_contacts,hl e,mem_union,mem_inside,mem_border]
    tauto
  have hd : Disjoint (inside g S) (border g S) :=
    disjoint_left.mpr fun e h h' =>
      mem_border.mp h' (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
  have h := quartic_contacts g S (fun i _ => hg.degree i)
  rw [he,card_union_of_disjoint hd] at h
  omega

/-- Any coloring constant along all exterior edges factors through the group map. -/
private theorem group_color {c : V → Bool} (hc : Flat g (inside g S)ᶜ c) :
    ∃ q : Finset V → Bool, ∀ v, q ((clusters g (inside g S)ᶜ univ).part v) = c v := by
  let L := clusters g (inside g S)ᶜ univ
  refine ⟨fun W => decide (∃ i ∈ W, c i = true),?_⟩
  intro v
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hc'⟩
    exact ((mem_part.mp hi).2.2 c (fun a ha => hc a (mem_inter.mp ha).1)).trans hc'
  intro h
  exact ⟨v,L.mem_part (mem_univ _),h⟩

private theorem connect_groups (hg : Quartic g)
    {Z R : Finset {e : E // e ∈ inside g S}}
    (h : let π := fun x : S => (clusters g (inside g S)ᶜ univ).part x.val
      ∀ f : Finset V → Bool, (∀ e ∈ Zᶜ ∪ R,
        f (π (paidGraph g S e).1) = f (π (paidGraph g S e).2)) →
        ∀ i j, f (π i) = f (π j)) :
    Connected g ((Z.image Subtype.val)ᶜ ∪ R.image Subtype.val) := by
  intro c hc i j
  have hout : Flat g (inside g S)ᶜ c := by
    intro e he
    refine hc e (mem_union_left _ (mem_compl.mpr ?_))
    intro hz
    obtain ⟨d,_,rfl⟩ := mem_image.mp hz
    exact mem_compl.mp he d.property
  obtain ⟨q,hq⟩ := group_color hout
  have hq' := h q (by
    intro d hd
    rw [hq,hq]
    refine hc d.val ?_
    rcases mem_union.mp hd with hd|hd
    · refine mem_union_left _ (mem_compl.mpr ?_)
      intro he
      obtain ⟨a,ha,he⟩ := mem_image.mp he
      exact mem_compl.mp hd (Subtype.ext he ▸ ha)
    exact mem_union_right _ (mem_image_of_mem _ hd))
  have hall (e : E) : c (g e).1 = c (g e).2 := by
    by_cases he : e ∈ inside g S
    · obtain ⟨hu,hv⟩ := mem_inside.mp he
      exact ((hq _).symm.trans (hq' ⟨_,hu⟩ ⟨_,hv⟩)).trans (hq _)
    exact hout e (mem_compl.mpr he)
  refine of_not_not ?_
  intro hn
  have hh := hg.cuts c ⟨_,_,hn⟩
  have hz : boundary g c = 0 := sum_eq_zero fun e _ => by simp [jump,hall e]
  omega

private theorem group_cut (hg : Quartic g) (S : Finset V) :
    let π := fun v : S => (clusters g (inside g S)ᶜ univ).part v.val
    ∀ f : Finset V → Bool, PathSubtour.Nonconstant (f ∘ π) →
      3 ≤ boundary (paidGraph g S) (f ∘ π) := by
  intro π f hn
  let L := clusters g (inside g S)ᶜ univ
  let c (x : V) := f (L.part x)
  obtain ⟨x,y,hxy⟩ := hn
  have h4 := hg.cuts c ⟨x.val,y.val,hxy⟩
  have he (e : E) (he : e ∉ inside g S) : L.part (g e).1 = L.part (g e).2 := by
    apply (L.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp
    exact mem_part.mpr ⟨mem_univ _,mem_univ _,fun q hq =>
      (hq e (mem_inter.mpr ⟨mem_compl.mpr he,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)).symm⟩
  have hcut : boundary (paidGraph g S) (f ∘ π) = boundary g c := by
    unfold boundary
    refine (sum_coe_sort (inside g S) (fun e => jump (c (g e).1) (c (g e).2))).trans ?_
    exact sum_subset (subset_univ _) (fun e _ h => by simp [c,he e h,jump])
  rw [hcut]
  omega

/-- The walk uses all edges outside the paid subgraph once.
Within the subgraph it omits Z and adds two copies of each edge of R. -/
theorem expand_terminal_walk (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hs : S.Nonempty) (hf : S ≠ univ) :
    ∃ Z R : Finset E, Z ⊆ inside g S ∧ R ⊆ Z ∧ EvenState g Z ∧ Connected g (Zᶜ ∪ R) ∧
      4 * S.card + 4 + 6 * R.card ≤ 3 * Z.card + paidCharge g S := by
  let I := univ.filter fun i : S => star g i.val ⊆ inside g S
  let π := fun v : S => (clusters g (inside g S)ᶜ univ).part v.val
  have hI (i : S) : i ∈ I ↔ star g i.val ⊆ inside g S := by simp [I]
  have hd (i) (hi : i ∈ I) : (star (paidGraph g S) i).card = 4 := by
    rw [paid_degree,inter_eq_left.mpr ((hI i).mp hi),hg.degree]
  have hpos : 4 ≤ (border g S).card := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,_,hy⟩ := exists_of_ssubset
      (show S ⊂ univ from ⟨subset_univ _,fun h => hf (Subset.antisymm (subset_univ _) h)⟩)
    rw [card_border_boundary]
    exact hg.cuts _ ⟨x,y,by simp [hx,hy]⟩
  have hne : Iᶜ.Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g S).card by omega)
    obtain ⟨x,hx,hxe⟩ := mem_biUnion.mp (border_contacts g S he)
    refine ⟨⟨x,hx⟩,mem_compl.mpr (fun h => ?_)⟩
    have hinside := mem_inside.mp ((hI _).mp h hxe)
    exact mem_border.mp he (iff_of_true hinside.1 hinside.2)
  obtain ⟨hinj,_⟩ := group_terminals hg hs hI
  have hloop (e : {e : E // e ∈ inside g S}) :
      (paidGraph g S e).1 ≠ (paidGraph g S e).2 :=
    fun he => hl e.val (congrArg Subtype.val he)
  obtain ⟨Z,R,hz,hr,hconn,hb⟩ := terminal_walk (paidGraph g S) hloop I hd π hinj hne
    (group_cut hg S)
  refine ⟨Z.image Subtype.val,R.image Subtype.val,?_,image_mono _ hr,lift_even hz,
    connect_groups hg hconn,?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact e.property
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ Subtype.val_injective]
  have ht := card_add_card_compl Z
  rw [Fintype.card_coe] at ht hb
  have := paid_counts hg hl S
  change _ ≤ 3 * Z.card + ((border g S).card + 4 * (Iᶜ.image π).card +
    2 * I.card + cutLoss (paidGraph g S) I)
  omega

#print axioms expand_terminal_walk

end
end RailBridge.Paired
