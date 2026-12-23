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

/-- The walk uses all edges outside the paid subgraph once.
Within the subgraph it omits Z and adds two copies of each edge of R. -/
theorem expand_terminal_walk (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hn : 1 < S.card) (hf : S ≠ univ)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary (paidGraph g S) f)
    (h3 : ∀ f, boundary (paidGraph g S) f = 3 → ∀ v : S,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star (paidGraph g S) v,
        jump (f (paidGraph g S e).1) (f (paidGraph g S e).2)) :
    ∃ Z R : Finset E, Z ⊆ inside g S ∧ R ⊆ Z ∧ EvenState g Z ∧ Connected g (Zᶜ ∪ R) ∧
      2 * S.card + 4 + 6 * R.card ≤ 3 * Z.card := by
  letI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  let I := univ.filter fun i : S => star g i.val ⊆ inside g S
  let π := fun v : S => (clusters g (inside g S)ᶜ univ).part v.val
  have hI (i : S) : i ∈ I ↔ star g i.val ⊆ inside g S := by simp [I]
  have hd (i) (hi : i ∈ I) : (star (paidGraph g S) i).card = 4 := by
    rw [paid_degree,inter_eq_left.mpr ((hI i).mp hi),hg.degree]
  have hs := card_pos.mp (show 0 < S.card by omega)
  have hpos : 4 ≤ (border g S).card := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,_,hy⟩ := exists_of_ssubset
      (show S ⊂ univ from ⟨subset_univ _,fun h => hf (Subset.antisymm (subset_univ _) h)⟩)
    rw [card_border_boundary]
    exact hg.cuts _ ⟨x,y,by simp [hx,hy]⟩
  have hterm := terminal_exits hg hc hI
  have hne : Iᶜ.Nonempty := by
    have := card_add_card_compl I
    rw [Fintype.card_coe] at this
    exact card_pos.mp (by omega)
  obtain ⟨hinj,hk⟩ := group_terminals hg hs hI
  have hloop (e : {e : E // e ∈ inside g S}) :
      (paidGraph g S e).1 ≠ (paidGraph g S e).2 :=
    fun he => hl e.val (congrArg Subtype.val he)
  obtain ⟨Z,R,hz,hr,hconn,hb⟩ := terminal_walk (paidGraph g S) hloop hc h3 I hd π hinj hne
  refine ⟨Z.image Subtype.val,R.image Subtype.val,?_,image_mono _ hr,lift_even hz,
    connect_groups hg hconn,?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact e.property
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ Subtype.val_injective]
  have ht := card_add_card_compl Z
  rw [Fintype.card_coe] at ht hb
  have := paid_counts hg hl S
  change 4 * (Iᶜ.image π).card ≤ _ at hk
  omega

#print axioms expand_terminal_walk

end
end RailBridge.Paired
