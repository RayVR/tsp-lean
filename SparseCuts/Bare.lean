import SparseCuts.Local

/-!
# Count the residual edges in the core

Each original core edge has at least one copy. At a vertex with
only three neighbors in the core, at least one such edge has two copies.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem edges (h : ∀ e ∈ across g K U, e ∉ S) (A : Finset E) :
    (across (graph g (leftOver A S)) K U).card + (A ∩ across g K U).card =
      2 * (across g K U).card := by
  let m := leftOver A S
  have he : (across (graph g m) K U).card = ∑ e ∈ across g K U, m e := by
    rw [show across (graph g m) K U = univ.filter (fun p => p.1 ∈ across g K U) by
      ext; simp [graph],card_filter,Fintype.sum_sigma]
    conv_rhs => rw [← univ_inter (across g K U),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun e _ => by
      by_cases h : e ∈ across g K U <;> simp [h]
  change (across (graph g m) K U).card + _ = _
  rw [he,inter_comm,← filter_mem_eq_inter,card_filter,card_eq_sum_ones (across g K U),
    mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun e he => by
    by_cases ha : e ∈ A <;> simp [m,leftOver,ha,h e he]

theorem bare (ha : ∀ v, (A ∩ star g v).card = 2)
    (hs : Strong g (vertices g S)ᶜ)
    (hu : U.Nonempty) (hU : U ⊂ (vertices g S)ᶜ) :
    4 ≤ (across (graph g (leftOver A S)) (vertices g S)ᶜ U).card ∧
    (2 ≤ U.card → 2 ≤ ((vertices g S)ᶜ \ U).card →
      5 ≤ (across (graph g (leftOver A S)) (vertices g S)ᶜ U).card) := by
  let K := (vertices g S)ᶜ
  have hv : 1 ≤ (K \ U).card := by
    obtain ⟨v,hv,hn⟩ := not_subset.mp hU.2
    exact card_pos.mpr ⟨_,mem_sdiff.mpr ⟨hv,hn⟩⟩
  have hl (W : Finset V) := edges (g := g) (K := K) (U := W) (S := S)
    (fun e he h => mem_compl.mp (mem_across.mp he).1 (ends_mem h).1) A
  have h₀ := hs U hU.1 1 le_rfl (by decide) (card_pos.mpr hu) hv
  have hsingle (W : Finset V) (hw : W.card = 1) :
      (A ∩ across g K W).card ≤ 2 := by
    obtain ⟨v,rfl⟩ := card_eq_one.mp hw
    rw [← ha v,← one_border]
    exact card_le_card (inter_subset_inter Subset.rfl inter_subset_right)
  have hh (h₁ : 2 ≤ U.card) (h₂ : 2 ≤ (K \ U).card) :
      5 ≤ (across (graph g (leftOver A S)) K U).card := by
    have h := hs U hU.1 2 (by decide) le_rfl h₁ h₂
    have := hl U
    have := card_le_card (inter_subset_right : A ∩ across g K U ⊆ _)
    change 2*2+1 ≤ (across g K U).card at h
    omega
  refine ⟨?_,hh⟩
  have := hl U
  change 2*1+1 ≤ (across g K U).card at h₀
  change 4 ≤ (across (graph g (leftOver A S)) K U).card
  by_cases h : 2 ≤ U.card
  · by_cases h' : 2 ≤ (K \ U).card
    · exact le_trans (by decide) (hh h h')
    have h'' := hsingle (K \ U) (by omega)
    rw [across_flip] at h''
    omega
  have := card_pos.mpr hu
  have := hsingle U (by omega)
  omega

#print axioms bare

end
end RailBridge.SparseCuts
