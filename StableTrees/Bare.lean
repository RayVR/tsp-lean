import StableTrees.Heights

/-!
# Two extensions of a cut of the core

Put both ends of each nearby connector on the far side, then on the near side.
Add the two cut sizes. Each edge of the bare cut counts twice.
The other terms form the boundary of the moved vertices.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

omit [Fintype V] [DecidableEq V] in
private theorem count_edge (T : Finset E) :
    T.card = ∑ e : E, if e ∈ T then 1 else 0 := by simp

theorem two_sides (g : E → V × V) (hd : Disjoint U W) :
    (border g U).card + (border g (U ∪ W)).card =
      2 * (across g Wᶜ U).card + (border g W).card := by
  rw [count_edge,count_edge (border g (U ∪ W)),count_edge (across g Wᶜ U),
    count_edge (border g W),mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h₁ := fun h : (g e).1 ∈ U => disjoint_left.mp hd h
  have h₂ := fun h : (g e).2 ∈ U => disjoint_left.mp hd h
  simp only [mem_border,mem_across,mem_union,mem_compl]
  by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
    by_cases hc : (g e).1 ∈ W <;> by_cases hi : (g e).2 ∈ W <;>
    simp [ha,hb,hc,hi] <;> tauto

omit [Fintype V] in
theorem at_tip (hl : ∀ e, (g e).1 ≠ (g e).2) (he : e ∈ border g U) {v : V}
    (hv : e ∈ star g v) (h : v ∈ vertices g S) :
    v ∈ vertices g (contacts g S U) := by
  obtain ⟨f,hf⟩ := (vertex_iff hl).mp h
  obtain ⟨hf,hf'⟩ := mem_inter.mp hf
  exact (vertex_iff hl).mpr ⟨f,mem_inter.mpr ⟨incident hl hf
    ((near_iff hl).mpr ⟨v,hf',hv⟩) he,hf'⟩⟩

theorem local_edges (hl : ∀ e, (g e).1 ≠ (g e).2) (m : E → ℕ) :
    across (graph g m) (vertices g (contacts g S U))ᶜ U ⊆
      across (graph g m) (vertices g S)ᶜ U := by
  intro p hp
  obtain ⟨hv,he⟩ := mem_inter.mp hp
  have h := copy_border.mp he
  obtain ⟨hx,hy⟩ := mem_inside.mp hv
  exact mem_inter.mpr ⟨mem_inside.mpr ⟨mem_compl.mpr
    (fun hm => mem_compl.mp hx (at_tip hl h (star_left hl _) hm)),mem_compl.mpr
    (fun hm => mem_compl.mp hy (at_tip hl h (star_right hl _) hm))⟩,he⟩

theorem no_cross (hs : Apart g r S) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : U ⊆ (vertices g S)ᶜ) {J : Finset E} (hj : J ⊆ S) :
    S ∩ border g U = ∅ ∧ S ∩ border g (U ∪ vertices g J) = ∅ := by
  have hn (e) (he : e ∈ S) : (g e).1 ∉ U ∧ (g e).2 ∉ U := by
    obtain ⟨ha,hb⟩ := ends_mem (g := g) he
    exact ⟨fun h => mem_compl.mp (hu h) ha,fun h => mem_compl.mp (hu h) hb⟩
  constructor
  · refine eq_empty_iff_forall_not_mem.mpr fun e he => ?_
    obtain ⟨ha,hb⟩ := hn e (mem_inter.mp he).1
    exact mem_border.mp (mem_inter.mp he).2 (iff_of_false ha hb)
  refine eq_empty_iff_forall_not_mem.mpr fun e he => ?_
  obtain ⟨he,hm⟩ := mem_inter.mp he
  obtain ⟨ha,hb⟩ := hn e he
  exact (mem_border.mp hm) (by simp only [mem_union,ha,hb,false_or]; exact closed_on hs hl hj he)

/-- One nearby connector leaves at least four edges on the bare cut. -/
theorem one_bare (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (ht : FactorSwap.Girth g 4)
    (hs : Apart g r S) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hb : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 8 ≤ (border g U).card)
    (hn : U.Nonempty) (hu : U ⊆ (vertices g S)ᶜ)
    (hv : U.card ≤ ((vertices g S)ᶜ \ U).card)
    (hj : (contacts g S U).card ≤ 1) :
    4 ≤ (across (graph g (leftOver A S)) (vertices g S)ᶜ U).card := by
  let H := graph g (leftOver A S)
  let J := contacts g S U
  let P := vertices g J
  have hJ : J ⊆ S := filter_subset _ _
  have hp : P ⊆ vertices g S := vertices_mono hJ
  have hd : Disjoint U P := disjoint_left.mpr fun _ h h' => mem_compl.mp (hu h) (hp h')
  have hcard : P.card = 2 * J.card := match_size hl (fun v =>
    (card_le_card (inter_subset_inter hJ Subset.rfl)).trans (hs.matching hl v))
  have h₁ := two_sides H hd
  have h₂ : (border H P).card ≤ 4 * P.card := tip_bound hg hl hs ha hS hp
  have h₃ : (across H Pᶜ U).card ≤ (across H (vertices g S)ᶜ U).card :=
    card_le_card (local_edges hl _)
  have h₄ : (U ∪ P).card = U.card + P.card := card_union_of_disjoint hd
  obtain ⟨h₀,h₅⟩ := no_cross hs hl hu hJ
  change 4 ≤ (across H (vertices g S)ᶜ U).card
  change J.card ≤ 1 at hj
  by_cases h : 2 ≤ U.card
  · have hcomp : 2 ≤ (U ∪ P)ᶜ.card := by
      refine (h.trans hv).trans (card_le_card ?_)
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      exact mem_compl.mpr fun h => (mem_union.mp h).elim hn (fun hh => mem_compl.mp hv (hp hh))
    have ha' : 8 ≤ (border H U).card := high hg hl h6 ha hS hb h
      (hcomp.trans (card_le_card (compl_subset_compl.mpr subset_union_left))) h₀
    have hb' : 8 ≤ (border H (U ∪ P)).card := high hg hl h6 ha hS hb (by omega) hcomp h₅
    omega
  have := card_pos.mpr hn
  have ha' : 2 * U.card + 4 ≤ (border H U).card := tiny hg hl ht ha hS hn (by omega) h₀
  have hb' : 2 * (U ∪ P).card + 4 ≤ (border H (U ∪ P)).card :=
    tiny hg hl ht ha hS (hn.mono subset_union_left) (by omega) h₅
  omega

#print axioms one_bare

end
end RailBridge.StableTrees
