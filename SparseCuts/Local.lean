import SparseCuts.Regions

/-!
# Cuts after deletion of the ends of one edge

Every proper cut has at least three edges. If both shores have
at least two vertices each, the cut has at least five edges.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem short (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : FactorSwap.Girth g 6)
    (hu : 1 ≤ U.card) (hs : U.card ≤ 5) : 2 * U.card + 2 ≤ (border g U).card := by
  have := StableTrees.count hg hl U
  have := ht U (card_pos.mp hu) (by omega)
  omega

theorem exits (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : FactorSwap.Girth g 6)
    (hw : Width g 4 10) (hk : 1 ≤ k) (hk' : k ≤ 4) (hu : k ≤ U.card) (hv : k ≤ Uᶜ.card) :
    2*k+2 ≤ (border g U).card := by
  by_cases h : U.card < 4
  · have := short hg hl ht (hk.trans hu) (by omega)
    omega
  by_cases h' : Uᶜ.card < 4
  · rw [show border g U = border g Uᶜ by ext; simp [not_iff_not]]
    have := short hg hl ht (hk.trans hv) (by omega)
    omega
  have := hw U (by omega) (by omega)
  omega

omit [Fintype V] in
theorem ends (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    (zone g 0 e).card = 2 ∧ (border g (zone g 0 e)).card ≤ 6 := by
  have hc : (zone g 0 e).card = 2 := by
    rw [zone,ball,match_size hl]
    · simp
    intro v
    exact (card_le_card inter_subset_left).trans (card_singleton e).le
  have h := StableTrees.count hg hl (zone g 0 e)
  have hh : 0 < (inside g (zone g 0 e)).card :=
    card_pos.mpr ⟨e,mem_inside.mpr (ends_mem (center hl 0 e))⟩
  exact ⟨hc,by omega⟩

theorem at_pair (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (hz : Z.card = 2) (hb : (border g Z).card ≤ 6) (hd : Disjoint U Z)
    (hu : k ≤ U.card) (hv : k ≤ (U ∪ Z)ᶜ.card) :
    2*k+1 ≤ (across g Zᶜ U).card := by
  have hc := card_union_of_disjoint hd
  have h := two_sides g hd
  by_cases hs : U.card ≤ 3
  · have := short hg hl ht (hk.trans hu) (by omega)
    have := short hg hl ht (U := U ∪ Z) (by omega) (by omega)
    omega
  have h₀ : k+2 ≤ Uᶜ.card := by
    rw [card_compl] at hv ⊢
    have := card_le_univ (U ∪ Z)
    omega
  have := exits hg hl ht hw (by omega) (by omega) (by omega : k+2 ≤ U.card) h₀
  have := exits hg hl ht hw hk (by omega) (by omega) hv
  omega

/-- Cut requirement on the graph induced by the remaining vertices. -/
def Strong (g : E → V × V) (K : Finset V) :=
  ∀ U ⊆ K, ∀ k : ℕ, 1 ≤ k → k ≤ 2 → k ≤ U.card → k ≤ (K \ U).card →
    2*k+1 ≤ (across g K U).card

def Good (g : E → V × V) (S : Finset E) :=
  Apart g 1 S ∧ Strong g (vertices g S)ᶜ

def Safe (g : E → V × V) (D : Finset E) := ∀ S ⊆ D, Good g S

theorem start (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : FactorSwap.Girth g 6)
    (hw : Width g 4 10) : Safe g ∅ := by
  intro S hs
  obtain rfl := subset_empty.mp hs
  refine ⟨by simp [Apart],?_⟩
  rw [show vertices g ∅ = ∅ by simp [vertices],compl_empty]
  intro U _ k hk hk' hu hv
  rw [across_full]
  rw [← compl_eq_univ_sdiff] at hv
  exact (Nat.le_succ _).trans (exits hg hl ht hw hk (by omega) hu hv)

#print axioms at_pair

end
end RailBridge.SparseCuts
