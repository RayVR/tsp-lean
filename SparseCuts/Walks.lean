import SparseCuts.Choose
import SparseCuts.Singleton
import SparseCuts.Bare
import FactorBridges.Walks

/-!
# Three walks without a bound on the expansion ratio

The first walk uses the first factor once and each connector twice.
Two connected even sets partition the residual copies.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

open scoped Classical

theorem full (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hs : Good g S) (h : ((vertices g S)ᶜ ∩ W).Nonempty) (hn : ¬ (vertices g S)ᶜ ⊆ W) :
    6 ≤ (border (graph g (leftOver A S)) W).card := by
  let H := graph g (leftOver A S)
  let K := (vertices g S)ᶜ
  obtain ⟨i,hi⟩ := even_border (even_left g (even_of_degree_two ha) S) W
  change (border H W).card = i+i at hi
  suffices 5 ≤ (border H W).card by change 6 ≤ (border H W).card; omega
  have hv : (K ∩ Wᶜ).Nonempty := by
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
    exact ⟨v,mem_inter.mpr ⟨hv,mem_compl.mpr hv'⟩⟩
  by_cases h₁ : (K ∩ W).card = 1
  · exact single_full hg hl ht ha hS hs.1 h₁
  by_cases h₂ : (K ∩ Wᶜ).card = 1
  · rw [show border H W = border H Wᶜ by ext; simp [not_iff_not]]
    exact single_full hg hl ht ha hS hs.1 h₂
  have hU : K ∩ W ⊂ K := ⟨inter_subset_left,fun h => hn (h.trans inter_subset_right)⟩
  have h₃ : 2 ≤ (K ∩ W).card := by
    have := card_pos.mpr (show (K ∩ W).Nonempty from h)
    omega
  have h₄ : 2 ≤ (K \ (K ∩ W)).card := by
    rw [show K \ (K ∩ W) = K ∩ Wᶜ by ext; simp]
    have := card_pos.mpr hv
    omega
  refine ((bare ha hs.2 h hU).2 h₃ h₄).trans (card_le_card ?_)
  change across H K (K ∩ W) ⊆ border H W
  intro a ha
  obtain ⟨hx,hy,hb⟩ := mem_across.mp ha
  exact mem_border.mpr (by simpa only [mem_inter,hx,hy,true_and] using hb)

theorem divide [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hs : Good g S) :
    let H := graph g (leftOver A S)
    ∃ X, Connected H X ∧ EvenState H X ∧ Connected H Xᶜ ∧ EvenState H Xᶜ := by
  intro H
  let C := (vertices g S)ᶜ
  have h4 : FactorSwap.Girth g 4 := fun U hn h => ht U hn (by omega)
  have hi := residual_core hs.1 hl le_rfl h4 hS
  have hn : C.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ∩ star g v).card by rw [ha]; decide)
    have hp : 0 < leftOver A S e := by simp [leftOver,(mem_inter.mp he).1]
    rcases hi ⟨e,0,hp⟩ with h|h
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  have he : EvenState H univ := even_left g (even_of_degree_two ha) S
  exact core_four C hn he hi (fun v hv => tip_degree hg hl hs.1 ha hS (by simpa [C] using hv))
    (fun _ hu hU => (bare ha hs.2 hu hU).1) (fun _ => full hg hl ht ha hS hs)

/-- Three common walks with simultaneous odd frequencies on all pairs of different factors. -/
theorem three_walks [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10) (hr : 2 ≤ t) (hw' : Width g t 16)
    (ha : ∀ v, (A ∩ star g v).card = 2)
    (hb : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 4 * cost t ≤ (border g U).card) :
    ∃ f : Fin 3 → E → ℕ,
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) ∧
      ∀ a b, ¬ (a ∈ A ↔ b ∈ A) → (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  obtain ⟨S,hS,hs,hc⟩ := choose hg hl ht hw hr hw' hb
  exact walks_of_residual ha hS hc (divide hg hl ht ha hS hs)

#print axioms three_walks

end
end RailBridge.SparseCuts
