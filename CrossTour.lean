import CrossCharge

/-!
# A tour at the subtour optimum

Each group occurs in one interval. The internal vertices of each long path occur in order.
This gives two crossings of each cut with a positive price.
-/

namespace RailJunction

open TSPRealTours CutObjectives

private def rows (b : Bool) : List City :=
  [1,12,13,14,15,16,17,4, 2,18,19,20,21,22,23,5, 3,6, 7,10, 8,11].map (liftV b)

def route : List City :=
  [liftV false 0, liftV true 0, Sum.inr true, liftV true 9, liftV false 9] ++
    rows false ++ rows true

theorem route_tour : IsTour (Sum.inr false) route := by
  have h : ((Sum.inr false : City) :: route).Nodup := by decide +kernel
  have hu : ((Sum.inr false : City) :: route).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h]
    decide +kernel
  obtain ⟨hn, hd⟩ := List.nodup_cons.mp h
  refine ⟨hd, hn, fun v => ?_⟩
  exact List.mem_cons.mp (List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ v))

theorem route_price : pathCost charge (Sum.inr false) route (Sum.inr false) = 17650 := by
  have hn (x y : City) : charge x y =
      (((if x = y then 0 else 1) + 100 * bill x y : ℕ) : ℝ) := by
    simp [charge, apply_ite Nat.cast]
  simp only [route, rows, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    pathCost, hn, ← Nat.cast_add]
  norm_cast

theorem tour_optimum : IsTour (Sum.inr false) route ∧
    pathCost charge (Sum.inr false) route (Sum.inr false) = 17650 ∧
    ∀ (r : City) l, IsTour r l → 17650 ≤ pathCost charge r l r := by
  refine ⟨route_tour, route_price, ?_⟩
  intro r l hl
  haveI : Nontrivial City := ⟨Sum.inr false, Sum.inr true, by decide⟩
  obtain ⟨z, hz, _, he⟩ := tour_point hl
  rw [← he charge charge_symm]
  exact charge_lower hz

#print axioms tour_optimum

end RailJunction
