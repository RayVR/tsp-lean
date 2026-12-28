import BoundaryPrices.Allowances

/-!
# A single excess among the three conflicts

Two inside splits cannot occur together. Two outside bans together
give all bans. Thus the total conflict bounds the sum for two splits.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable {α : ℝ} {K : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    {L : X → K → Prop} {H : Y → K → Prop}

theorem one_excess [Nonempty K] (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hl : ∀ i k t, L i k → L i t → k = t)
    (hr : ∀ j k t, H j k → H j t → k ≠ t → ∀ a, H j a)
    (hm : (∑ i ∈ univ.filter (splitTest L none), p i) +
      (∑ j ∈ univ.filter (banTest H none), q j) ≤ (∑ j, q j) + 2*α) :
    ∃ s : K, ∀ k ≠ s, (∑ i ∈ univ.filter (fun i => L i k), p i) +
      (∑ j ∈ univ.filter (fun j => H j k), q j) ≤ (∑ j, q j) + α := by
  let I (k) := univ.filter fun i => L i k
  let J (k) := univ.filter fun j => H j k
  let d (k) := (∑ i ∈ I k, p i) + ∑ j ∈ J k, q j
  by_cases h : ∃ s, (∑ j, q j) + α < d s
  · obtain ⟨s,hs⟩ := h
    refine ⟨s,fun k hne => ?_⟩
    have hd : Disjoint (I k) (I s) := disjoint_left.mpr fun i hi hi' =>
      hne (hl i k s (mem_filter.mp hi).2 (mem_filter.mp hi').2)
    have hu : I k ∪ I s ⊆ univ.filter (splitTest L none) := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ i,?_⟩
      change ∃ t, L i t
      rcases mem_union.mp hi with h|h
      · exact ⟨k,(mem_filter.mp h).2⟩
      exact ⟨s,(mem_filter.mp h).2⟩
    have hi : J k ∩ J s ⊆ univ.filter (banTest H none) := by
      intro j hj
      obtain ⟨h,h'⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hr j k s (mem_filter.mp h).2 (mem_filter.mp h').2 hne⟩
    have h₁ := sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hp i)
    rw [sum_union hd] at h₁
    have h₂ := sum_le_sum_of_subset_of_nonneg hi (fun j _ _ => hq j)
    have h₃ := sum_le_sum_of_subset_of_nonneg (subset_univ (J k ∪ J s)) (fun j _ _ => hq j)
    have h₄ := sum_union_inter (s₁ := J k) (s₂ := J s) (f := q)
    change d k ≤ _
    unfold d at hs ⊢
    linarith only [hs,hm,h₁,h₂,h₃,h₄]
  push_neg at h
  exact ⟨Classical.arbitrary K,fun k _ => h k⟩

#print axioms one_excess

end
end RailBridge.ShorePrice
