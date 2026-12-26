import ClusterBits
import LaminarPacking
import HammingCuts

/-!
# A two-bit demand for the full subtour optimum

Choose the labels after the metric. Each cut with a positive price
has a nonzero sum. Thus the two bits retain all cut prices.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {c : V → V → ℝ}

private theorem all_cities {F : Finset (Finset V)} (hl : RootedClusters.Laminar F)
    (hf : ∀ S ∈ F, S.Nonempty ∧ S ≠ univ) :
    ∃ d : V → Bool → 𝔽, (∑ v, d v) = 0 ∧ (∀ v, d v ≠ 0) ∧
      ∀ A ∈ F, (∑ v ∈ A, d v) ≠ 0 := by
  let G := F ∪ univ.image fun v : V => ({v} : Finset V)
  have he (S : Finset V) : S ∈ G ↔ S ∈ F ∨ ∃ v, S = {v} := by
    simp [G,eq_comm]
  have hg : RootedClusters.Laminar G := by
    intro A ha B hb
    rcases (he A).mp ha with ha|⟨v,rfl⟩
    · rcases (he B).mp hb with hb|⟨v,rfl⟩
      · exact hl A ha B hb
      by_cases hv : v ∈ A
      · exact Or.inr (Or.inl (singleton_subset_iff.mpr hv))
      exact Or.inr (Or.inr (disjoint_singleton_right.mpr hv))
    by_cases hv : v ∈ B
    · exact Or.inl (singleton_subset_iff.mpr hv)
    exact Or.inr (Or.inr (disjoint_singleton_left.mpr hv))
  have hG (S : Finset V) (hs : S ∈ G) : S.Nonempty ∧ S ≠ univ := by
    rcases (he S).mp hs with h|⟨v,rfl⟩
    · exact hf _ h
    obtain ⟨w,hw⟩ := exists_ne v
    exact ⟨singleton_nonempty _,fun h => hw (mem_singleton.mp (h.symm ▸ mem_univ w))⟩
  obtain ⟨d,hd,ha⟩ := laminar_labels hg (fun A hA => (hG A hA).1) univ univ_nonempty 0
    (fun h => ((hG univ h).2 rfl).elim)
  refine ⟨d,hd,fun v => ?_,fun A hA => ha _ (mem_union_left _ hA) (subset_univ _)⟩
  simpa using ha {v} ((he _).mpr (Or.inr ⟨v,rfl⟩)) (subset_univ _)

/-- The metric can select one two-bit demand before any label tests. -/
theorem two_bit_hamming (r : V) (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ (d : V → Bool → 𝔽) (H : AddGroupSeminorm (Option Bool × V → 𝔽)) (x : V → V → ℝ),
      (∑ v, d v) = 0 ∧ (∀ v, d v ≠ 0) ∧ Hamming H ∧ Short c H (block Bool) ∧ IsLPOptimum c x ∧
      H (∑ v, (block Bool v).linear (d v)) = objective c x := by
  obtain ⟨L,x,hL,hl,hx,hval⟩ := exact_hamming r hs hz hn ht
  have hmin (y) (hy : SubtourFeasible y) : objective c x ≤ objective c y :=
    hval.symm.le.trans (hL.bound r hl (demand_zero r) hy)
  have hb : 0 ≤ objective c x := hval ▸ apply_nonneg L (target r)
  obtain ⟨p,hp,hsum,hc⟩ := cut_packing r hs hz hn ht hb hmin
  obtain ⟨q,hq,he,hu,hlam⟩ := laminar_packing hp hsum hc
  let F := (univ.filter fun A => 0 < q A).image Subtype.val
  have hf (A : Finset V) (hA : A ∈ F) : A.Nonempty ∧ r ∉ A := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp hA
    exact S.property
  obtain ⟨d,hd,hpos,ha⟩ := all_cities hlam
    (fun A hA => ⟨(hf A hA).1,fun h => (hf A hA).2 (h.symm ▸ mem_univ _)⟩)
  have hv (A : Side r) (hA : 0 < q A) : (∑ v ∈ A.val, d v) ≠ 0 :=
    ha _ (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,rfl⟩)
  obtain ⟨H,hH,hshort,hval'⟩ := of_packing hq he hu hv
  exact ⟨d,H,x,hd,hpos,hH,hshort,⟨hx,hmin⟩,hval'⟩

#print axioms two_bit_hamming

end
end RailBridge.Transport
