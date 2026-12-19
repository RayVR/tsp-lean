import FourFeasible

/-!
# Subtour feasibility from cuts on unions of full blocks

Finite linear blocks divide the vertex set `Σ i : I, W i`.
A symmetric matrix has nonnegative entries, a zero diagonal, and row sum `2` at each vertex.
Each suffix cut on each block has weight `2`.
The cut weight is `2` or more for each block union with two or more blocks on each side.
Then the matrix is subtour feasible.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

/-- Give the union of all vertices in the blocks of `S`. -/
def armUnion {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] (S : Finset I) : Finset (Σ i, W i) :=
  Finset.univ.filter (fun v => v.1 ∈ S)

/-- Show that the union of one block is equal to the image of that block. -/
lemma armUnion_singleton {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (i : I) :
    armUnion W {i} = Finset.univ.image (Sigma.mk i : W i → Σ k, W k) := by
  ext ⟨k, w⟩
  simp only [armUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · rintro rfl
    exact ⟨w, rfl⟩
  · rintro ⟨u, h⟩
    exact (congrArg Sigma.fst h).symm

/-- Show that the complement of a block union is the union of the complement. -/
lemma armUnion_compl {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (S : Finset I) :
    (armUnion W S)ᶜ = armUnion W Sᶜ := by
  ext v
  simp [armUnion]

section TightBlocks

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- The weight of the cut of a block with tight suffix cuts is `2`. -/
lemma cutWeight_armUnion_singleton
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (i : I)
    (ht : ∀ w : W i, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) :
    FractionalCuts.cutWeight x (armUnion W {i}) = 2 := by
  rw [armUnion_singleton]
  exact cutWeight_image_of_tight_suffix (Sigma.mk i : W i → Σ k, W k) ht

/-- Tight suffix cuts and valid cuts on block unions give all subtour inequalities. -/
theorem arm_union_subtourFeasible
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    (hdiag : ∀ v, x v v = 0)
    (hnn : ∀ u v, 0 ≤ x u v)
    (hrow : ∀ v, ∑ w, x v w = 2)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hunion : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 ≤ FractionalCuts.cutWeight x (armUnion W S)) :
    FractionalCuts.SubtourFeasible x := by
  have hdeg : ∀ v, FractionalCuts.degree x v = 2 := degree_eq_two_of_row_sum hdiag hrow
  have hblock_cut : ∀ i : I, FractionalCuts.cutWeight x (armUnion W {i}) = 2 := fun i =>
    cutWeight_armUnion_singleton i (ht i)
  have hblock_sub : ∀ i : I, ∀ U ⊆ armUnion W {i}, U.Nonempty →
      2 ≤ FractionalCuts.cutWeight x U := by
    intro i U hU hUne
    rw [armUnion_singleton] at hU
    exact cutWeight_subset_leg_ge_two hsym hnn hdeg (Sigma.mk i : W i → Σ k, W k)
      (fun _ _ h => by cases h; rfl) (ht i) U hU hUne
  refine ⟨hsym, hdiag, hnn, hdeg, ?_⟩
  have hmain : ∀ n : ℕ, ∀ T : Finset (Σ i, W i), Tᶜ.card = n →
      T.Nonempty → T ≠ Finset.univ → 2 ≤ FractionalCuts.cutWeight x T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTne hTuniv
      by_cases hsplit : ∃ i : I, (T ∩ armUnion W {i}).Nonempty ∧ ¬ armUnion W {i} ⊆ T
      · obtain ⟨i, hinter_ne, hnot_sub⟩ := hsplit
        let B : Finset (Σ k, W k) := armUnion W {i}
        by_cases hall : T ∪ B = Finset.univ
        · have hTc_sub : Tᶜ ⊆ B := by
            intro v hv
            have hvU : v ∈ T ∪ B := by
              rw [hall]
              exact Finset.mem_univ v
            rcases Finset.mem_union.mp hvU with hvT | hvB
            · exact False.elim ((Finset.mem_compl.mp hv) hvT)
            · exact hvB
          have hTc_ne : Tᶜ.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            exact hTuniv (by rw [← compl_compl T, h, Finset.compl_empty])
          rw [← FractionalCuts.cutWeight_compl hsym T]
          exact hblock_sub i Tᶜ hTc_sub hTc_ne
        · obtain ⟨b, hbB, hbT⟩ := Finset.not_subset.mp hnot_sub
          have hssub : (T ∪ B)ᶜ ⊂ Tᶜ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.compl_subset_compl.mpr Finset.subset_union_left, ?_⟩
            intro heq
            have hb_mem : b ∈ (T ∪ B)ᶜ := by
              rw [heq]
              exact Finset.mem_compl.mpr hbT
            exact (Finset.mem_compl.mp hb_mem) (Finset.mem_union_right T hbB)
          have hlt : (T ∪ B)ᶜ.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card hssub
          have hTB_ne : (T ∪ B).Nonempty := hTne.mono Finset.subset_union_left
          have hcut_union : 2 ≤ FractionalCuts.cutWeight x (T ∪ B) :=
            ih _ hlt (T ∪ B) rfl hTB_ne hall
          have hcut_inter : 2 ≤ FractionalCuts.cutWeight x (T ∩ B) :=
            hblock_sub i (T ∩ B) Finset.inter_subset_right hinter_ne
          have hB_cut : FractionalCuts.cutWeight x B = 2 := hblock_cut i
          have hcross_nn : 0 ≤ FractionalCuts.crossWeight x (T \ B) (B \ T) :=
            Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v
          have hsub := cutWeight_submodularity hsym T B
          linarith
      · push_neg at hsplit
        let S : Finset I := T.image Sigma.fst
        have hTS : T = armUnion W S := by
          ext v
          constructor
          · intro hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
          · intro hv
            have hvS : v.1 ∈ S := (Finset.mem_filter.mp hv).2
            rcases Finset.mem_image.mp hvS with ⟨u, huT, huv⟩
            have huB : u ∈ armUnion W {v.1} := by
              simp [armUnion, huv]
            have hsub : armUnion W {v.1} ⊆ T :=
              hsplit v.1 ⟨u, Finset.mem_inter.mpr ⟨huT, huB⟩⟩
            have hvB : v ∈ armUnion W {v.1} := by
              simp [armUnion]
            exact hsub hvB
        have hS_ne : S.Nonempty := hTne.image Sigma.fst
        have hSc_ne : Sᶜ.Nonempty := by
          have hTc_ne : Tᶜ.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            exact hTuniv (by rw [← compl_compl T, h, Finset.compl_empty])
          obtain ⟨v, hv⟩ := hTc_ne
          refine ⟨v.1, Finset.mem_compl.mpr ?_⟩
          intro hvS
          have hvT : v ∈ T := by
            rw [hTS]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩
          exact (Finset.mem_compl.mp hv) hvT
        rw [hTS]
        by_cases hS1 : S.card = 1
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
          rw [hi]
          exact le_of_eq (hblock_cut i).symm
        · by_cases hSc1 : Sᶜ.card = 1
          · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hSc1
            rw [← FractionalCuts.cutWeight_compl hsym (armUnion W S), armUnion_compl, hi]
            exact le_of_eq (hblock_cut i).symm
          · have hS2 : 2 ≤ S.card := by
              have hpos : 0 < S.card := Finset.card_pos.mpr hS_ne
              omega
            have hSc2 : 2 ≤ Sᶜ.card := by
              have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc_ne
              omega
            exact hunion S hS2 hSc2
  intro T hTne hTuniv
  exact hmain Tᶜ.card T rfl hTne hTuniv

end TightBlocks

#print axioms armUnion_singleton
#print axioms armUnion_compl
#print axioms cutWeight_armUnion_singleton
#print axioms arm_union_subtourFeasible

end TightChain
