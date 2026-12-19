import UnionRigid
import StrictCuts
import HalfSlots
import PortSplitWeight
import PortHalfRound
import SupportExtreme

/-!
# Extreme points on tight chains

The cut weight exceeds two for each block union with two or more blocks on each side.
Then the suffix equations have a unique solution on the support of each extreme point.
Thus the point equals its half-integral projection from a permutation.
At each top vertex the rank bound forces an incident edge of weight one or more.
With four or more blocks this edge stays in the block.
-/

namespace TightChain

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
variable {x : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- Strict cuts between groups of blocks force half-integrality at an extreme point. -/
theorem strict_union_half
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight x (armUnion W S)) :
    ∀ u v, ∃ k : ℕ, 2 * x u v = k := by
  have h : SubtourFeasible x := hx.1
  obtain ⟨_, hb, hn, hr, hp, hu⟩ :=
    exists_port_split x armUp h.symm h.nonneg h.row_sum (armUp_hout_of_tight_suffixes h ht)
  obtain ⟨y, hy, hd, _, hr', hu', hh, hz, _⟩ :=
    half_of_port_split (c := x) h.diag_zero h.symm hb hn hr hp hu
  have he : y = x := tight_union_rigid hx ht
    (fun S h₁ h₂ he => ((hs S h₁ h₂).ne he.symm).elim) hy hd hr' hz
    (tight_suffixes_of_armUp_hout hy hd hr' hu')
  rw [← he]
  exact hh

/-- The top vertex of each block has an internal edge of weight one or more. -/
theorem strict_union_top
    (hn : 4 ≤ Fintype.card I)
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight x (armUnion W S))
    (i : I) : ∃ v : W i, v ≠ ⊤ ∧ 1 ≤ x ⟨i, ⊤⟩ ⟨i, v⟩ := by
  have h : SubtourFeasible x := hx.1
  have hh := strict_union_half hx ht hs
  have ht0 : ¬ ∃ v, armUp (W := W) ⟨i, ⊤⟩ v := by
    rw [exists_armUp_iff_ne_top]
    simp
  obtain ⟨⟨j, v⟩, hv⟩ := exists_ge_one_of_no_higher h hh (armUp_hout_of_tight_suffixes h ht)
    (fun _ h1 h2 h3 h4 h5 => tight_union_rigid hx ht
      (fun S h₁ h₂ he => ((hs S h₁ h₂).ne he.symm).elim) h1 h2 h3 h4
      (tight_suffixes_of_armUp_hout h1 h2 h3 h5)) ⟨i, ⊤⟩ ht0
  by_cases hij : i = j
  · subst j
    refine ⟨v, ?_, hv⟩
    rintro rfl
    rw [h.diag_zero] at hv
    norm_num at hv
  · rcases external_edge_eq_zero_or_half hn h ht hh hs hij ⊤ v with he | he <;> linarith

/-- A cost minimum on the face has a tight union or has a simple four-regular quotient.
Each initial tight cut stays tight and no new edge enters the support. -/
theorem tight_union_or_four_regular
    (hn : 4 ≤ Fintype.card I) (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (c : (Σ i, W i) → (Σ i, W i) → ℝ) :
    ∃ y ∈ Set.extremePoints ℝ {z | SubtourFeasible z}, objective c y ≤ objective c x ∧
      (∀ u v, 0 < y u v → 0 < x u v) ∧
      (∀ T, cutWeight x T = 2 → cutWeight y T = 2) ∧
      ((∃ S : Finset I, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ cutWeight y (armUnion W S) = 2) ∨
        ((∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight y (armUnion W S)) ∧
        (∀ u v, ∃ k : ℕ, 2 * y u v = k) ∧
        (∀ i, Nontrivial (W i)) ∧
        (∀ i j : I, i ≠ j → bundleMass y i j = 0 ∨ bundleMass y i j = 1 / 2) ∧
        (∀ i : I, ((univ.erase i).filter fun j => bundleMass y i j = 1 / 2).card = 4) ∧
        (∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
          6 ≤ ((S ×ˢ Sᶜ).filter fun p => bundleMass y p.1 p.2 = 1 / 2).card))) := by
  obtain ⟨y, hy, hcost, hsup, hcut⟩ := extreme_on_support hx c
  have h : SubtourFeasible y := hy.1
  have hty := fun i (w : W i) => hcut _ (ht i w)
  refine ⟨y, hy, hcost, hsup, hcut, ?_⟩
  by_cases hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight y (armUnion W S)
  · have hh := strict_union_half hy hty hs
    obtain ⟨h1, h2, _⟩ := strict_bundles_four_regular hn h hty hh hs
    refine Or.inr ⟨hs, hh, ?_, h1, h2, fun _ hu hv =>
      six_le_card_cutEdges_half_bundleMass hn h hty hh hs hu hv⟩
    intro i
    obtain ⟨v, hv, _⟩ := strict_union_top hn hy hty hs i
    exact ⟨v, ⊤, hv⟩
  · push_neg at hs
    obtain ⟨S, hS, hSc, hle⟩ := hs
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hne : (armUnion W S).Nonempty :=
      ⟨⟨i, ⊤⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hproper : armUnion W S ≠ univ := by
      intro he
      have hm : (⟨j, ⊤⟩ : Σ k, W k) ∈ armUnion W S := he.symm ▸ mem_univ _
      exact mem_compl.mp hj (mem_filter.mp hm).2
    exact Or.inl ⟨S, hS, hSc, le_antisymm hle (h.subtour _ hne hproper)⟩

#print axioms strict_union_half
#print axioms strict_union_top
#print axioms tight_union_or_four_regular

end TightChain
