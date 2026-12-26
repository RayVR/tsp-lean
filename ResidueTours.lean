import ResidueHeights
import FourThirds

/-!
# Two circles and real heights

For a fixed accuracy use the same two circles at every order.
A small perimeter at each price level controls the cost of a connection.
The height test controls the cost of the assignment.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open TSPRealTours FractionalCuts
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {c x : V → V → ℝ} {h : ℕ}

/-- The choice of increments can precede the point, the starting city and the budget. -/
theorem height_interval (hh : 1 < h) (hs : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ d : V → Label h, (∑ v, d v) = 0 ∧ (∀ t, ShortAt h (level c t) d) ∧
      ∀ x, SubtourFeasible x → ∀ r B,
        ((∃ l, IsTour r l ∧ pathCost c r l r ≤ B) → Heights c d B) ∧
        (Heights c d B → ∃ l, IsTour r l ∧ pathCost c r l r ≤ B + 4 / (h:ℝ) * objective c x) := by
  obtain ⟨d,hd,hc⟩ := level_labels c hh
  refine ⟨d,hd,hc,fun _ hx r B => ?_⟩
  rw [heights_iff_assignment hz hn ht]
  exact ⟨fun ⟨_,hl,hp⟩ => of_tour hd hl hp,fun hb => assignment_tour hh hs hz hn ht hc hx hb r⟩

/-- Both the increments and the initial labels can vary with the bound.
Only one circle must have small perimeter at each level. -/
theorem tour_iff_heights (hx : SubtourFeasible x) (hs : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) (r : V) (B : ℝ) :
    (∃ l, IsTour r l ∧ pathCost c r l r ≤ B) ↔
      ∀ m : ℕ, 1 < m → ∃ h : ℕ, m ≤ h ∧ ∃ d : V → Label h,
        (∀ t, ShortAt h (level c t) d) ∧ Heights c d (B + objective c x / h) := by
  constructor
  · rintro ⟨l,hl,hp⟩ m hm
    obtain ⟨d,_,hc,h⟩ := height_interval hm hs hz hn ht
    refine ⟨m,le_rfl,d,hc,(h x hx r _).1 ⟨l,hl,hp.trans (le_add_of_nonneg_right ?_)⟩⟩
    exact div_nonneg (objective_nonneg_of_entries hx hn) (by positivity)
  intro H
  obtain ⟨a,l,hl,hmin⟩ := DirectedGap.tour_minimum c
  obtain ⟨s,hs',he⟩ := SelectedCutTours.reanchor r a hl
  refine ⟨s,hs',?_⟩
  rw [he]
  by_contra! hc
  let C := pathCost c a l a
  have hgap : 0 < C - B := sub_pos.mpr hc
  obtain ⟨m,hm⟩ := exists_nat_gt (5 * objective c x / (C - B))
  obtain ⟨h,hh,d,hd,hb⟩ := H (m+2) (by omega)
  have hh' : 1 < h := by omega
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hlt := (div_lt_iff₀ hgap).mp
    (hm.trans_le (show (m:ℝ) ≤ h by exact_mod_cast (show m ≤ h by omega)))
  obtain ⟨q,hq,hcost⟩ := assignment_tour hh' hs hz hn ht hd hx
    ((heights_iff_assignment hz hn ht).mp hb) r
  have hu : C ≤ B + objective c x / h + 4 / (h:ℝ) * objective c x :=
    (hmin _ _ hq).trans hcost
  field_simp at hu
  linarith only [(le_div_iff₀ hp).mp hu,hlt]

#print axioms height_interval
#print axioms tour_iff_heights

end
end RailBridge.Residues
