import RailAverage
import BalancedTurns
import ShortcutMix
import TourHull
import DirectedPrice

/-!
# The tour hull of three rails

The rail average bounds each symmetric objective. The separation theorem
puts each paired rail mixture in the Hamiltonian tour polytope.
-/

namespace RailMixture

open Finset FractionalCuts TSPRealTours TourHull
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Three disjoint rails with two or more cities each require six or more cities. -/
theorem six_le_card
    (L : Fin 3 → List V) (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length) : 6 ≤ Fintype.card V := by
  simpa using card_ge_rails L (three_rail_nodup hall)
    (fun _ _ hij => three_rails_disjoint hall hij) (three_cover hcover) hL

private theorem minimum_at_root
    (hn : 3 ≤ Fintype.card V) (r : V) (c : V → V → ℝ) :
    ∃ l, IsTour r l ∧ ∀ q, IsTour r q →
      pathCost c r l r ≤ pathCost c r q r := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, l, ht, hmin⟩ := DirectedGap.tour_minimum c
  by_cases har : a = r
  · subst a
    exact ⟨l, ht, fun q hq ↦ hmin r q hq⟩
  · have hr : r ∈ l := (ht.2.2 r).resolve_left (Ne.symm har)
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hr
    refine ⟨q ++ a :: p, SelectedCutTours.rotate_isTour a r p q ht, ?_⟩
    intro z hz
    rw [← SelectedCutTours.rotate_cost c a r p q]
    exact hmin r z hz

omit [DecidableEq V] in
theorem objective_mix
    (c x : V → V → ℝ) (T : V → V → V → ℝ) (s : ℝ) :
    objective c (mix x T s) =
      (1 - s) * objective c x + s * objective c (joined T) := by
  unfold objective mix
  simp only [mul_add, mul_left_comm (c _ _) (1 - s),
    mul_left_comm (c _ _) s, sum_add_distrib, ← mul_sum]
  ring

/-- A signed cost estimate gives a single point in the tour hull. -/
theorem mix_of_signed (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x) {T : V → V → V → ℝ} (hT : Paired x T) (s : ℝ)
    (h : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → ∀ m : ℝ,
      (∀ l, IsTour r l → m ≤ pathCost c r l r) →
      m ≤ (1 - s) * objective c x + s * objective c (joined T)) :
    mix x T s ∈ convexHull ℝ (points r) := by
  apply TourHull.mem_convexHull hn r
  · intro a b
    unfold mix
    rw [hx.symm a b, joined_symm hT.1.symm a b]
  · intro c hc
    obtain ⟨l, ht, hmin⟩ := minimum_at_root hn r c
    refine ⟨l, ht, ?_⟩
    rw [objective_mix]
    exact h c hc _ hmin

/-- Each full pairing gives a point in the Hamiltonian tour polytope. -/
theorem paired_mix_mem_tour_hull
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    {T : V → V → V → ℝ} (hT : Paired x T) :
    mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r) := by
  have hn : 3 ≤ Fintype.card V := (six_le_card L hall hcover hL).trans' (by decide)
  apply mix_of_signed hn r hx hT
  intro c hc m hmin
  have e := paired_cycle_jump r L (three_rail_nodup hall)
    (fun _ _ hij => three_rails_disjoint hall hij) (three_cover hcover) hL
    (Equiv.addRight 1) (Equiv.addRight 1) (by decide) (by decide) (by decide) (by decide)
    hx (fun d hd => (hvalue d hd).trans (triangle_value r d hd L).symm) hT c hc
  rw [hvalue c hc, e]
  simpa only [one_div] using rail_average c hc r m hmin L hL hall hcover

/-- A balanced pairing exists and gives the same tour-hull mixture. -/
theorem exists_balanced_mix
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L) :
    ∃ T, Paired x T ∧ (∀ S ∈ sides V, defect T S ≤ 0) ∧
      mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r) := by
  have hn : 3 ≤ Fintype.card V := (six_le_card L hall hcover hL).trans' (by decide)
  obtain ⟨T, hT, hbalanced⟩ := balanced_pairs hx hn
  exact ⟨T, hT, hbalanced, paired_mix_mem_tour_hull r L hall hcover hL hx hvalue hT⟩

#print axioms paired_mix_mem_tour_hull
#print axioms exists_balanced_mix

end
end RailMixture
