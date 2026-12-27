import SixBlocks.Pinch

/-!
# The increase in rank at a shared subdivision

A price on either half puts a price on the original edge.
A new city can give a new label only if all four edges have prices
and the row misses the two original edges.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V D K : Type} [Fintype V] [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {g : D ⊕ K × Bool → V × V}

def charged (P : Finset (D ⊕ (K × Bool) × Bool)) : Finset (D ⊕ K × Bool) :=
  (univ.filter fun e => Sum.inl e ∈ P).disjSum
    (univ.filter fun u => ∃ s, Sum.inr (u,s) ∈ P)

def four_paid (P : Finset (D ⊕ (K × Bool) × Bool)) : Finset K :=
  univ.filter fun u => ∀ t s, Sum.inr ((u,t),s) ∈ P

omit [Fintype V] [DecidableEq D] [DecidableEq K] in
theorem pinch_connected (ha : Connected g univ) : Connected (pinch g) univ := by
  intro f hf
  have hh (i : K) (t s) :
      f (.inl (side (g (.inr (i,t))) s)) = f (.inr i) :=
    hf (.inr ((i,t),s)) (mem_univ _)
  have h : ∀ v w, f (.inl v) = f (.inl w) := by
    apply ha (fun v => f (.inl v))
    rintro (e|⟨i,t⟩) _
    · exact hf (.inl e) (mem_univ _)
    exact (hh i t false).trans (hh i t true).symm
  have hv (u : V ⊕ K) : ∃ v, f u = f (.inl v) := by
    cases u with
    | inl v => exact ⟨_,rfl⟩
    | inr i => exact ⟨_,(hh i false false).symm⟩
  intro x y
  obtain ⟨v,hv'⟩ := hv x
  obtain ⟨w,hw⟩ := hv y
  exact hv'.trans ((h v w).trans hw.symm)

theorem pinch_labels {Y : Type} [DecidableEq Y]
    (ha : Connected g univ) (x : D ⊕ K × Bool → Bool) (b : Bool)
    (P : Finset (D ⊕ (K × Bool) × Bool)) (f : V ⊕ K → Y)
    (hf : ∀ e, e ∈ color (strands x) b ∨ e ∉ P → f (pinch g e).1 = f (pinch g e).2) :
    (univ.image f).card - 1 ≤ repairRank g (color x b) (charged P) +
      ∑ i ∈ four_paid P, if ∀ t, x (.inr (i,t)) ≠ b then 1 else 0 := by
  let X := univ.image (fun v : V => f (.inl v))
  let U := (four_paid P).filter fun i => ∀ t, x (.inr (i,t)) ≠ b
  have hh (i : K) (t s) (h : x (.inr (i,t)) = b ∨ Sum.inr ((i,t),s) ∉ P) :
      f (.inl (side (g (.inr (i,t))) s)) = f (.inr i) := by
    apply hf (.inr ((i,t),s))
    simpa [color,strands] using h
  have h1 : X.card - 1 ≤ repairRank g (color x b) (charged P) := by
    refine labels_le_repair_rank ha (fun v => f (.inl v)) ?_
    rintro (e|⟨i,t⟩) he
    · apply hf (.inl e)
      simpa [color,strands,charged] using he
    have h (s : Bool) : x (.inr (i,t)) = b ∨ Sum.inr ((i,t),s) ∉ P := by
      rcases he with he|he
      · exact Or.inl (mem_filter.mp he).2
      exact Or.inr fun h => he (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,s,h⟩))
    exact (hh i t false (h false)).trans (hh i t true (h true)).symm
  have h2 : univ.image f ⊆ X ∪ U.image (fun i => f (.inr i)) := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    rcases v with v|i
    · exact mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
    by_cases h : ∃ t s, x (.inr (i,t)) = b ∨ Sum.inr ((i,t),s) ∉ P
    · obtain ⟨t,s,ht⟩ := h
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,hh i t s ht⟩)
    have hu : i ∈ U := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,fun t s => Classical.byContradiction
        fun hh' => h ⟨t,s,Or.inr hh'⟩⟩,fun t ht => h ⟨t,false,Or.inl ht⟩⟩
    exact mem_union_right _ (mem_image.mpr ⟨i,hu,rfl⟩)
  have h3 : (univ.image f).card ≤ X.card + U.card :=
    ((card_le_card h2).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)
  rw [← card_filter]
  change _ ≤ _ + U.card
  omega

#print axioms pinch_connected
#print axioms pinch_labels

end
end RailBridge.SixBlock
