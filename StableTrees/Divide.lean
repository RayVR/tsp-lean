import StableTrees.Bare

/-!
# Divide all residual copies between two walks

The core excludes both ends of each connector. Its bare cuts have at
least four edges. Each cut through the core has at least six edges
when it includes all vertices on one side or the other.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

theorem divide [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (hr : 10*K < r) (hs : Apart g r S)
    (h6 : SixCuts g) (ht : FactorSwap.Girth g 4)
    (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hb : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 8 ≤ (border g U).card) :
    let H := graph g (leftOver A S)
    ∃ X, Connected H X ∧ EvenState H X ∧ Connected H Xᶜ ∧ EvenState H Xᶜ := by
  intro H
  let C := (vertices g S)ᶜ
  have hi := residual_core hs hl (by omega) ht hS
  have hn : C.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ∩ star g v).card by rw [ha]; decide)
    have hp : 0 < leftOver A S e := by simp [leftOver,(mem_inter.mp he).1]
    rcases hi ⟨e,0,hp⟩ with h|h
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  have he : EvenState H univ := even_left g (even_of_degree_two ha) S
  apply core_four C hn he hi (fun v hv => tip_degree hg hl hs ha hS (by simpa [C] using hv))
  · intro W hw hw'
    obtain ⟨U,hu,hne,_,hcard,hc,hj,hsub⟩ := small_shore g (Subset.rfl : C ⊆ C) hw'.subset
      (by rwa [inter_eq_right.mpr hw'.subset]) hw'.2 (leftOver A S)
    apply le_trans _ (card_le_card hsub)
    by_contra! h
    have hb' := unaffected hl (Subset.rfl : C ⊆ C) A U
    have h₁ := at_most_one hg hl hx hr hs hj hcard (hb'.trans h.le)
    exact absurd (one_bare hg hl h6 ht hs ha hS hb (hne.mono inter_subset_right) hu hc h₁)
      (not_le_of_gt h)
  intro W hw hw'
  obtain ⟨U,_,hn',_,hc,_,hj,hsub⟩ := small_shore g (subset_univ C) (subset_univ W)
    hw hw' (leftOver A S)
  rw [across_full,across_full] at hsub
  exact (full_small hg hl hx hr hs h6 ha hS hn' hc hj).trans (card_le_card hsub)

#print axioms divide

end
end RailBridge.StableTrees
