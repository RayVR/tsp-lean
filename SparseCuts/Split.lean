import SparseCuts.Local

/-!
# Find a small side of a weak cut of the new core

The two cuts in the old core meet only along the new cut.
The extra edges in their union leave the two removed vertices.
At least one of the two cuts has at most seven edges.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem left_part (hu : U ⊆ C \ Z) (ha : e ∈ inside g C)
    (he : e ∈ border g U) : e ∈ across g (C \ Z) U ∪ border g Z := by
  have h₁ := fun h : (g e).1 ∈ U => (mem_sdiff.mp (hu h)).2
  have h₂ := fun h : (g e).2 ∈ U => (mem_sdiff.mp (hu h)).2
  simp only [mem_union,mem_across,mem_border,mem_sdiff,mem_inside] at *
  tauto

omit [Fintype V] in
theorem both_parts (hu : U ⊆ K) (he : e ∈ border g U) (he' : e ∈ border g (K \ U)) :
    e ∈ across g K U := by
  have h₁ := fun h : (g e).1 ∈ U => hu h
  have h₂ := fun h : (g e).2 ∈ U => hu h
  simp only [mem_across,mem_border,mem_sdiff] at *
  tauto

omit [Fintype V] in
theorem split_cut (hu : U ⊆ C \ Z) (hp : ∀ e, e ∉ P → e ∈ inside g C)
    (hc : (across g (C \ Z) U).card ≤ 4) (hz : (border g Z).card ≤ 6) :
    (border g U \ P).card ≤ 7 ∨ (border g ((C \ Z) \ U) \ P).card ≤ 7 := by
  let K := C \ Z
  let a := border g U \ P
  let b := border g (K \ U) \ P
  have h₁ : a ∪ b ⊆ across g K U ∪ border g Z := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact left_part hu (hp e (mem_sdiff.mp h).2) (mem_sdiff.mp h).1
    rw [← across_flip (A := U)]
    exact left_part sdiff_subset (hp e (mem_sdiff.mp h).2) (mem_sdiff.mp h).1
  have h₂ : a ∩ b ⊆ across g K U := by
    intro e he
    exact both_parts hu (mem_sdiff.mp (mem_inter.mp he).1).1 (mem_sdiff.mp (mem_inter.mp he).2).1
  have := (card_le_card h₁).trans (card_union_le _ _)
  have := card_le_card h₂
  have := card_union_add_card_inter a b
  change (across g K U).card ≤ 4 at hc
  change a.card ≤ 7 ∨ b.card ≤ 7
  omega

omit [Fintype V] in
theorem small (hu : U ⊆ C \ Z) (hp : ∀ e, e ∉ P → e ∈ inside g C)
    (hc : (across g (C \ Z) U).card ≤ 4) (hz : (border g Z).card ≤ 6)
    (hj : SmallSide g t P J) :
    (J ∩ U).card < t ∨ (J ∩ ((C \ Z) \ U)).card < t := by
  rcases split_cut hu hp hc hz with h|h
  · rcases hj U h with hh|hh
    · exact .inl hh
    exact .inr ((card_le_card (fun _ he => mem_sdiff.mpr
      ⟨(mem_inter.mp he).1,(mem_sdiff.mp (mem_inter.mp he).2).2⟩)).trans_lt hh)
  rcases hj _ h with hh|hh
  · exact .inr hh
  exact .inl ((card_le_card (fun _ he => mem_sdiff.mpr
    ⟨(mem_inter.mp he).1,fun hn => (mem_sdiff.mp hn).2 (mem_inter.mp he).2⟩)).trans_lt hh)

#print axioms small

end
end RailBridge.SparseCuts
