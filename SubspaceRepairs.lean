import RepairRectangles

/-!
# Hall inequalities in the geometry of the boundary

Two sets specify the available resources. A single subspace
tests compatibility of the actions that can use only those resources.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {R : I → J → Prop} {A : I → E → Prop} {B : J → E → Prop}
    {p : I → ℝ} {q : J → ℝ} {cap : E → ℝ}

open Classical

/-- Only rows in P whose available resources all lie in D. -/
def confined (P : I → Prop) (A : I → E → Prop) (D : Finset E) : Finset I :=
  univ.filter fun i => P i ∧ ∀ e, A i e → e ∈ D

theorem mem_confined {P : I → Prop} {D : Finset E} {i : I} :
    i ∈ confined P A D ↔ P i ∧ ∀ e, A i e → e ∈ D := by
  simp [confined]

variable [DecidableEq E] {K : Type} {L : K → I → Prop} {H : K → J → Prop}

/-- Test a family of rectangles that contains each nonempty blocked rectangle. -/
theorem route_iff_blocks (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (hfree : ∀ k i j, L k i → H k j → ¬ R i j)
    (hbig : ∀ (S : Finset I) (T : Finset J), S.Nonempty → T.Nonempty →
      (∀ i ∈ S, ∀ j ∈ T, ¬ R i j) →
      ∃ k, (∀ i ∈ S, L k i) ∧ ∀ j ∈ T, H k j) :
    Routed p q R (fun i j e => A i e ∧ B j e) cap ↔
    ∀ k (D F : Finset E), (∑ i ∈ confined (L k) A D, p i) +
      (∑ j ∈ confined (H k) B F, q j) ≤ (∑ j, q j) + ∑ e ∈ D ∩ F, cap e := by
  rw [route_iff_rectangles he]
  constructor
  · intro h k D F
    let S := confined (L k) A D
    let T := confined (H k) B F
    have hi := h S Tᶜ (D ∩ F) (fun i hi j hj =>
      hfree k i j (mem_confined.mp hi).1 (mem_confined.mp (not_not.mp (fun hn => hj (mem_compl.mpr hn)))).1)
      (fun _ hi _ hj e hf hg => mem_inter.mpr
        ⟨(mem_confined.mp hi).2 e hf,(mem_confined.mp (not_not.mp (fun hn => hj (mem_compl.mpr hn)))).2 e hg⟩)
    change (∑ i ∈ S, p i) + ∑ j ∈ T, q j ≤ _
    linarith only [hi,sum_add_sum_compl T q]
  intro h S T U hn ha
  have hu : 0 ≤ ∑ e ∈ U, cap e := sum_nonneg fun _ _ => hc _
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS,sum_empty]
    exact add_nonneg (sum_nonneg fun _ _ => hq _) hu
  rcases Tᶜ.eq_empty_or_nonempty with ht|ht
  · have hq' := sum_add_sum_compl T q
    rw [ht,sum_empty,add_zero] at hq'
    rw [hq',← he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hp i)).trans
      (le_add_of_nonneg_right hu)
  obtain ⟨k,hl,hr⟩ := hbig S Tᶜ hS ht (fun i hi j hj => hn i hi j (mem_compl.mp hj))
  let D := univ.filter fun e => ∃ i ∈ S, A i e
  let F := univ.filter fun e => ∃ j ∈ Tᶜ, B j e
  have hD : S ⊆ confined (L k) A D := fun i hi =>
    mem_confined.mpr ⟨hl i hi,fun _ hae => mem_filter.mpr ⟨mem_univ _,i,hi,hae⟩⟩
  have hF : Tᶜ ⊆ confined (H k) B F := fun j hj =>
    mem_confined.mpr ⟨hr j hj,fun _ hbe => mem_filter.mpr ⟨mem_univ _,j,hj,hbe⟩⟩
  have hU : D ∩ F ⊆ U := by
    intro e h'
    obtain ⟨i,hi,hA⟩ := (mem_filter.mp (mem_inter.mp h').1).2
    obtain ⟨j,hj,hB⟩ := (mem_filter.mp (mem_inter.mp h').2).2
    exact ha i hi j (mem_compl.mp hj) e hA hB
  have hi := sum_le_sum_of_subset_of_nonneg hD (fun i _ _ => hp i)
  have hj := sum_le_sum_of_subset_of_nonneg hF (fun j _ _ => hq j)
  have hk := sum_le_sum_of_subset_of_nonneg hU (fun e _ _ => hc e)
  linarith only [hi,hj,hk,h k D F,sum_add_sum_compl T q]

/-- One subspace suffices for each budget test. It includes all left labels and
lies in the kernels of all right labels of the blocked rectangle. -/
theorem route_iff_subspaces {M : Type} [Field K] [AddCommGroup M] [Module K M]
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (x : I → M) (y : J → M →ₗ[K] K) (hR : ∀ i j, R i j ↔ y j (x i) ≠ 0) :
    Routed p q R (fun i j e => A i e ∧ B j e) cap ↔
    ∀ (W : Submodule K M) (D F : Finset E),
      (∑ i ∈ confined (fun i => x i ∈ W) A D, p i) +
      (∑ j ∈ confined (fun j => W ≤ LinearMap.ker (y j)) B F, q j) ≤
      (∑ j, q j) + ∑ e ∈ D ∩ F, cap e := by
  apply route_iff_blocks hp hq he hc
    (L := fun (W : Submodule K M) i => x i ∈ W) (H := fun W j => W ≤ LinearMap.ker (y j))
  · exact fun _ i j hi hj h => (hR i j).mp h (LinearMap.mem_ker.mp (hj hi))
  intro S T _ _ h
  refine ⟨Submodule.span K (x '' (S : Set I)),?_,?_⟩
  · exact fun i hi => Submodule.subset_span (Set.mem_image_of_mem x hi)
  intro j hj
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact LinearMap.mem_ker.mpr (not_ne_iff.mp fun hn => h i hi j hj ((hR i j).mpr hn))

#print axioms route_iff_blocks
#print axioms route_iff_subspaces

end
end RailBridge.Interface
