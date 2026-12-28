import StableTrees.Tips

/-!
# Full cut sizes when no connector crosses

A closed shore of the second factor has at least eight exits.
On every other shore that factor contributes at least two edges.
A shore with three vertices has two extra exits by the absence of triangles.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

omit [Fintype V] in
theorem count (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (U : Finset V) :
    U.card * 4 = (border g U).card + 2 * (inside g U).card := by
  simpa [hg.degree] using shore_degrees hl univ U

omit [Fintype V] in
theorem count_two (hl : ∀ e, (g e).1 ≠ (g e).2) (ha : ∀ v, (A ∩ star g v).card = 2)
    (U : Finset V) :
    U.card * 2 = (A ∩ border g U).card + 2 * (A ∩ inside g U).card := by
  simpa [ha] using shore_degrees hl A U

omit [Fintype V] in
theorem short_exit (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : ∀ v, (A ∩ star g v).card = 2)
    (ht : FactorSwap.Girth g L) (hn : U.Nonempty) (hu : U.card < L) :
    2 * U.card + 2 ≤ (border g U).card ∧ 2 ≤ (A ∩ border g U).card := by
  have := count hg hl U
  have := count_two hl ha U
  have := ht U hn hu
  have := card_le_card (inter_subset_right : A ∩ inside g U ⊆ inside g U)
  omega

theorem high (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hb : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 8 ≤ (border g U).card)
    (hu : 2 ≤ U.card) (hv : 2 ≤ Uᶜ.card)
    (h0 : S ∩ border g U = ∅) :
    8 ≤ (border (graph g (leftOver A S)) U).card := by
  have he := edges_left g hS U
  rw [h0,card_empty] at he
  have h := count_two hl (other_factor hg ha) U
  by_cases h' : Aᶜ ∩ border g U = ∅
  · have hw := hb U (card_pos.mp (by omega)) (by intro h; simp [h] at hv)
      (fun e ha => by_contra fun h => eq_empty_iff_forall_not_mem.mp h' e
        (mem_inter.mpr ⟨ha,mem_border.mpr h⟩))
    omega
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h')
  have hw := h6 U hu hv
  rw [← card_border_boundary] at hw
  omega

omit [Fintype V] in
theorem tiny (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 4) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hn : U.Nonempty) (hu : U.card < 4)
    (h0 : S ∩ border g U = ∅) :
    2 * U.card + 4 ≤ (border (graph g (leftOver A S)) U).card := by
  have he := edges_left g hS U
  rw [h0,card_empty] at he
  obtain ⟨h₁,h₂⟩ := short_exit hg hl (other_factor hg ha) ht hn hu
  omega

/-- After the first walk, a cut through the core still has at least six copies. -/
theorem full_small (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (hr : 10*K < r) (hs : Apart g r S)
    (h6 : SixCuts g) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hn : ((vertices g S)ᶜ ∩ U).Nonempty) (hu : U.card ≤ Uᶜ.card)
    (hc : Joins g univ U) : 6 ≤ (border (graph g (leftOver A S)) U).card := by
  let H := graph g (leftOver A S)
  have he := edges_left g hS U
  change (border H U).card + _ = _ at he
  apply le_of_not_gt
  intro h
  obtain ⟨k,hk⟩ := even_border (even_left g (even_of_degree_two ha) S) U
  change (border H U).card = k+k at hk
  change (border H U).card < _ at h
  have h0 := unaffected hl (show (vertices g S)ᶜ ⊆ univ from subset_univ _) A U
  rw [across_full] at h0
  have h1 := at_most_one hg hl hx hr hs hc hu (h0.trans (by change (border H U).card ≤ 4; omega))
  have hsub : S ∩ border g U ⊆ contacts g S U := fun e hh =>
    incident hl (mem_inter.mp hh).1 (mem_union_left _ (star_left hl e)) (mem_inter.mp hh).2
  have hm := (card_le_card hsub).trans h1
  have hm' : (S ∩ border g U).card ≤ (Aᶜ ∩ border g U).card :=
    card_le_card (inter_subset_inter hS Subset.rfl)
  by_cases hh : 2 ≤ U.card
  · have h' := h6 U hh (hh.trans hu)
    rw [← card_border_boundary] at h'
    omega
  have hp : 0 < U.card := card_pos.mpr (hn.mono inter_subset_right)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  have hv : v ∉ vertices g S := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hx,hv⟩ := mem_inter.mp hx
    exact mem_singleton.mp hv ▸ mem_compl.mp hx
  rw [vertex_iff hl,not_nonempty_iff_eq_empty] at hv
  rw [one_border g,hg.degree,other_factor hg ha,hv,card_empty] at he
  omega

#print axioms full_small

end
end RailBridge.StableTrees
