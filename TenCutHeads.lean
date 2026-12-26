import TenCutSizes
import Prescribed.Separators
import TerminalSearch.Expansion
import CycleMidpoint.Minority

/-!
# Boundary data for nested cuts of size ten

The head of each edge selects its color by the bipartition.
A balanced boundary has five ends of each class on the chosen side.
The five incoming edges must use both classes.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

/-- The large side condition on both sides of a ten-edge cut. -/
def Large (g : E → V × V) (X : Finset V) :=
  8 ≤ X.card ∧ 8 ≤ Xᶜ.card ∧ (border g X).card = 10

/-- Orient shores away from a fixed vertex. They are nested or disjoint. -/
def Nested (g : E → V × V) (r : V) :=
  ∀ A B, Large g A → Large g B → r ∉ A → r ∉ B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def shade (g : E → V × V) (z : V → Bool) (X : Finset V) (e : E) :=
  if (g e).1 ∈ X then z (g e).1 else z (g e).2

def ports (g : E → V × V) (z : V → Bool) (X : Finset V) (b : Bool) :=
  (border g X).filter fun e => shade g z X e = b

/-- The only shores that require a constraint. -/
def Relevant (g : E → V × V) (z : V → Bool) (r : V) (X : Finset V) :=
  Large g X ∧ r ∉ X ∧ ∀ b, (ports g z X b).card = 5

def Mixed (g : E → V × V) (z : V → Bool) (X : Finset V) (T : Finset E) :=
  T ⊆ border g X ∧ T.card = 5 ∧ ∀ b, T ≠ ports g z X b

def Allowed (g : E → V × V) (z : V → Bool) (r : V) (C : Finset V) (T : Finset E) :=
  (C = univ ∧ T = ∅) ∨ (Relevant g z r C ∧ Mixed g z C T)

omit [DecidableEq E] in
theorem Allowed.subset (h : Allowed g z r C T) : T ⊆ border g C := by
  rcases h with ⟨_,rfl⟩ | h
  · exact empty_subset _
  exact h.2.1

omit [Fintype V] [DecidableEq E] in
theorem border_disjoint (g : E → V × V) (A : Finset V) :
    Disjoint (inside g A) (border g A) := by
  exact disjoint_left.mpr fun _ h' he =>
    mem_border.mp he (iff_of_true (mem_inside.mp h').1 (mem_inside.mp h').2)

omit [Fintype V] in
theorem contacts_eq (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset V) :
    contacts g A = inside g A ∪ border g A := by
  ext e
  simp only [mem_contacts,hl e,mem_union,mem_inside,mem_border]
  tauto

theorem Allowed.count (h : Allowed g z r C T) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) : (inside g C ∪ T).card = 2 * C.card := by
  rw [card_union_of_disjoint ((border_disjoint g C).mono_right h.subset)]
  have hd := paid_counts hg hl C
  rcases h with ⟨rfl,rfl⟩ | h
  · simp [border] at hd
    simp only [card_empty,card_univ]
    omega
  have := h.1.1.2.2
  have := h.2.2.1
  omega

omit [DecidableEq E] in
theorem ten_lower (hw : CutBound g) (ha : 4 ≤ A.card) (hc : 4 ≤ Aᶜ.card) :
    10 ≤ (border g A).card := by
  rw [card_border_boundary]
  apply hw _ 4 (by decide) le_rfl
  rintro (_|_)
  · simpa [side,show univ.filter (fun v => v ∉ A) = Aᶜ from by ext; simp] using hc
  · simpa [side,filter_mem_eq_inter] using ha

omit [Fintype V] in
theorem border_difference (g : E → V × V) (ha : A ⊆ C) :
    (border g (C \ A)).card + 2 * (border g C ∩ border g A).card =
      (border g C).card + (border g A).card := by
  simp only [border, inter_filter, inter_univ,filter_filter,card_filter, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ C := fun h => ha h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ C := fun h => ha h
  by_cases h₁' : (g e).1 ∈ C <;> by_cases h₂' : (g e).2 ∈ C <;>
    by_cases h₃ : (g e).1 ∈ A <;> by_cases h₄ : (g e).2 ∈ A <;> simp_all

/-- No subset receives more prescribed heads than its total capacity. -/
theorem boundary_capacity (ht : T ⊆ border g C) (h : T = ∅ ∨ Large g C ∧ T.card = 5)
    (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (ha : A ⊆ C) :
    (inside g A).card + (T ∩ border g A).card ≤ 2 * A.card := by
  have hd := paid_counts hg hl A
  suffices 2 * (T ∩ border g A).card ≤ (border g A).card by omega
  have hsub := card_le_card (inter_subset_inter ht (show border g A ⊆ border g A from Subset.rfl))
  rcases h with rfl|⟨⟨hc,hc',he⟩,ht'⟩
  · simp
  have hco {W : Finset V} (hs : W ⊆ C) : 4 ≤ Wᶜ.card :=
    (show 4 ≤ Cᶜ.card by omega).trans (card_le_card (fun _ h =>
      mem_compl.mpr (fun hw' => mem_compl.mp h (hs hw'))))
  by_cases hs : 4 ≤ A.card
  · have := ten_lower hw hs (hco ha)
    have := card_le_card (show T ∩ border g A ⊆ T from inter_subset_left)
    omega
  have hd' := card_sdiff_add_card_eq_card ha
  have := ten_lower (A := C \ A) hw (by omega)
    (hco sdiff_subset)
  have := border_difference g ha
  omega

#print axioms boundary_capacity

end
end RailBridge.Paired.Ten
