import ComponentBorders
import TerminalSearch.Contacts
import TripleLines.Rows

/-!
# Internal cuts of a block with six ports

In a set with internal boundary at most twice its order, the induced
edges and ports can account for degree two at every city.
Two disjoint sets of this kind must have twelve edges between their
sides of any separating cut.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V}

/-- For a smaller side of size one to five, require three, five,
seven, nine or eleven edges. From size six on, require twelve. -/
def Separated (g : E → V × V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → A.card ≤ (S \ A).card →
    min 12 (2 * A.card + 1) ≤ (across g S A).card

theorem Separated.between (hs : Separated g S) (A : Finset V) (ha : A ⊆ S)
    (hu : ∃ U ⊆ A, U.Nonempty ∧ (across g S U).card ≤ 2 * U.card)
    (hw : ∃ W ⊆ S \ A, W.Nonempty ∧ (across g S W).card ≤ 2 * W.card) :
    12 ≤ (across g S A).card := by
  have side (B : Finset V) (hb : B ⊆ S) (hle : B.card ≤ (S \ B).card)
      (h : ∃ U ⊆ B, U.Nonempty ∧ (across g S U).card ≤ 2 * U.card) :
      12 ≤ (across g S B).card := by
    obtain ⟨U,hu,hn,hd⟩ := h
    have h₁ := card_le_card hu
    have h₂ := card_le_card (sdiff_subset_sdiff (Subset.refl S) hu)
    have h₃ := hs U (hu.trans hb) hn (h₁.trans (hle.trans h₂))
    have h₄ := hs B hb (hn.mono hu) hle
    omega
  rcases le_total A.card (S \ A).card with h|h
  · exact side A ha h hu
  have hh := side (S \ A) sdiff_subset (by rwa [sdiff_sdiff_eq_self ha]) hw
  rwa [across_flip] at hh

theorem split_border (g : E → V × V) (ha : A ⊆ S) :
    (border g A).card = (across g S A).card + (border g S ∩ contacts g A).card := by
  rw [border_decomp ha]
  have h : border g S ∩ border g A = border g S ∩ contacts g A := by
    refine Subset.antisymm (inter_subset_inter_left (border_contacts _ _)) ?_
    intro e he
    obtain ⟨hs,hc⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨hs,mem_border.mpr fun h => ?_⟩
    rcases (mem_contacts.mp hc).2 with hx|hx
    · exact mem_border.mp hs (iff_of_true (ha hx) (ha (h.mp hx)))
    exact mem_border.mp hs (iff_of_true (ha (h.mpr hx)) (ha hx))
  rw [h]

theorem Separated.size (hs : Separated g S) (ha : A ⊆ S) :
    12 ≤ (across g S A).card ∨ 2 * A.card < (across g S A).card ∨
      2 * (S \ A).card < (across g S A).card ∨ A = ∅ ∨ S \ A = ∅ := by
  by_contra! h
  exact (not_le.mpr h.1) (hs.between A ha ⟨A,Subset.rfl,nonempty_iff_ne_empty.mpr h.2.2.2.1,h.2.1⟩
    ⟨_,Subset.rfl,nonempty_iff_ne_empty.mpr h.2.2.2.2,by rw [across_flip];exact h.2.2.1⟩)

theorem Separated.three (hs : Separated g S) (ha : A ⊆ S)
    (hne : A.Nonempty) (hproper : A ≠ S) : 3 ≤ (across g S A).card := by
  have ha' := card_pos.mpr hne
  have hne' := sdiff_nonempty.mpr (show ¬ S ⊆ A from fun h => hproper (Subset.antisymm ha h))
  have h := card_pos.mpr hne'
  have := hs.size ha
  rcases this with h|h|h|h|h <;> first | omega | exact (hne.ne_empty h).elim | exact (hne'.ne_empty h).elim

#print axioms Separated.three

/-- A boundary edge has one specified end in the block. -/
def pin (g : E → V × V) (S : Finset V) (e : E) : V :=
  if (g e).1 ∈ S then (g e).1 else (g e).2

omit [DecidableEq E] in
theorem pin_mem {e : E} (he : e ∈ border g S) : pin g S e ∈ S := by
  have := mem_border.mp he
  unfold pin
  split <;> tauto

theorem pin_contact {e : E} (he : e ∈ border g S) (ha : A ⊆ S) :
    e ∈ contacts g A ↔ pin g S e ∈ A := by
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ S := fun h => ha h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ S := fun h => ha h
  have hx := mem_border.mp he
  have hn := (mem_contacts.mp (border_contacts _ _ he)).1
  rw [mem_contacts,pin]
  split <;> tauto

theorem Separated.distinct (hs : Separated g S) (hg : Quartic g)
    (hb : (border g S).card = 6) : Set.InjOn (pin g S) (border g S) := by
  intro i hi j hj he
  let v := pin g S i
  have hv : {v} ⊆ S := singleton_subset_iff.mpr (pin_mem hi)
  have hstar : border g {v} = star g v := by
    ext e
    simp [mem_border,Paired.star]
  have hq := split_border g hv
  rw [hstar,hg.degree] at hq
  have hn : {v} ≠ S := by
    intro h
    rw [← h,hstar,hg.degree] at hb
    contradiction
  have hw := hs.three hv (singleton_nonempty _) hn
  by_contra hne
  have h : 1 < (border g S ∩ contacts g {v}).card := one_lt_card.mpr
    ⟨i,mem_inter.mpr ⟨hi,(pin_contact hi hv).mpr (mem_singleton_self v)⟩,
      j,mem_inter.mpr ⟨hj,(pin_contact hj hv).mpr (mem_singleton.mpr he.symm)⟩,hne⟩
  omega

theorem Separated.order (hs : Separated g S) (hg : Quartic g)
    (hb : (border g S).card = 6) : 6 ≤ S.card := by
  have h : (border g S).image (pin g S) ⊆ S := image_subset_iff.mpr fun _ he => pin_mem he
  simpa only [card_image_of_injOn (hs.distinct hg hb),hb] using card_le_card h

#print axioms Separated.order

end
end RailBridge.SixBlock
