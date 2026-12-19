import PetersenMetricPacking
import PetersenWalks
import TriangleDistance

/-!
# Sharp metrics for uniform Petersen expansions

The same metric attains the ratio and makes the specified half-integral
extreme point optimal for the subtour relaxation.
-/

namespace Petersen

open Finset FractionalCuts RailBridge RailBridge.Subdivision RailMixture TSPRealTours

noncomputable section

variable {n : ℕ} {r : Subdivision.City Edge n}
    {x : Subdivision.City Edge n → Subdivision.City Edge n → ℝ}

private theorem exact_list {m : ℕ} {c : Subdivision.City Edge n → Subdivision.City Edge n → ℝ}
    (hs : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u v z, c u z ≤ c u v + c v z)
    (hx : objective c x = 15 * (n + 2))
    {b : ℕ} (hb : ∀ l, IsTour r l → (b : ℝ) ≤ pathCost c r l r)
    (hw : WalkPacking x m (m * (b : ℝ) / (15 * (n + 2)))) :
    ∃ l : Fin m → List (Subdivision.City Edge n),
      (∀ j, IsTour r (l j) ∧ pathCost c r (l j) r = b) ∧
      ∀ C : Subdivision.City Edge n → Subdivision.City Edge n → ℝ,
        (∀ u v, C u v = C v u) → (∀ u, C u u = 0) →
        (∀ u v z, C u z ≤ C u v + C v z) →
        (∑ j, pathCost C r (l j) r) ≤
          m * (b : ℝ) / (15 * (n + 2)) * objective C x := by
  obtain ⟨l,hl,hcost⟩ := hw.tours (expansion_size n) r
  refine ⟨l,?_,hcost⟩
  have hu := hcost c hs hz ht
  rw [hx,div_mul_cancel₀ _ (by positivity : 15 * ((n : ℝ) + 2) ≠ 0)] at hu
  have hh : ∀ j ∈ univ, (b : ℝ) ≤ pathCost c r (l j) r := fun j _ => hb _ (hl j)
  have he : ∑ _ : Fin m, (b : ℝ) = ∑ j, pathCost c r (l j) r := by
    apply le_antisymm (sum_le_sum hh)
    simpa using hu
  intro j
  exact ⟨hl j, ((sum_eq_sum_iff_of_le hh).mp he j (mem_univ _)).symm⟩

/-- The LP optimum and the tour optimum hold for one positive metric.
The same list gives the sharp upper bound at this point for all metrics. -/
theorem uniform_petersen_gap (n : ℕ) (hn : 0 < n) (r : Subdivision.City Edge n) :
    let V := Subdivision.City Edge n
    let m := if n = 1 then 30 else 30 * (n + 2)
    let b := 5 * (4 * n + 6) + min n 2
    ∃ (x c : V → V → ℝ) (l : Fin m → List V),
      SubtourFeasible x ∧ Value r rotor x ∧
      x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1) ∧
      ¬ HasStrictCycleCuts x ∧
      (∀ u, c u u = 0) ∧ (∀ u v, c u v = c v u) ∧
      (∀ u v, u ≠ v → 0 < c u v) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ i (s : Fin n), c (i,s.castSucc) (i,s.succ) = 1) ∧
      (∀ p, c (tip n p) (tip n (rotor p)) = 2) ∧
      objective c x = 15 * (n + 2) ∧
      (∀ y, SubtourFeasible y → 15 * (n + 2 : ℝ) ≤ objective c y) ∧
      (∀ a L, IsTour a L → (b : ℝ) ≤ pathCost c a L a) ∧
      (∀ j, IsTour r (l j) ∧ pathCost c r (l j) r = b) ∧
      ∀ C : V → V → ℝ, (∀ u v, C u v = C v u) → (∀ u, C u u = 0) →
        (∀ u v z, C u z ≤ C u v + C v z) →
        (∑ j, pathCost C r (l j) r) ≤
          m * (b : ℝ) / (15 * (n + 2)) * objective C x := by
  dsimp only
  obtain ⟨x,hx,hv⟩ := uniform_rail_point hn r rotor rotor_ne rotor_four
  have hsep := no_two_cycle rotor_ne rotor_three
  obtain ⟨c,hz,hs,_,hp,ht,hstep,hcap,hcx,hmin,hbound⟩ :=
    exists_triangle_distance hn rotor_ne hsep rotor_four hx hv
  rw [show Fintype.card Edge = 15 by decide,
    show ((15 : ℕ) : ℝ) = 15 by norm_num] at hcx hmin
  have hb := hbound _ (price_lower hn hx hv)
  obtain ⟨l,hl,hcost⟩ :=
    exact_list hs hz ht hcx (hb r) (optimal_packing hn hx hv)
  have hd := fun (i j : Edge) (h : i ≠ j) => rails_disjoint n h
  have hL (i : Edge) : 2 ≤ (rails n i).length := by rw [rails_length]; omega
  have ho (p) : ∃ m : ℕ, Odd m ∧ (rotor ^ m) p = p :=
    ⟨3, by decide, rotor_three p⟩
  obtain ⟨hext,hhalf⟩ := cap_extreme r (rails n) rotor (expansion_size n)
    (port_injective r (rails n) (rails_nodup n) hd hL) ho hx hv
  have hnc : ¬ HasStrictCycleCuts x :=
    not_cycleCuts_of_simple_caps hx hd hL hv (by simp [Edge]) rotor_ne
      (fun {p q} e => simple_core p q (Sym2.eq_iff.mp e))
  exact ⟨x,c,l,hx,hv,hext,hhalf,hnc,hz,hs,hp,ht,hstep,hcap,hcx,hmin,hb,hl,hcost⟩

#print axioms uniform_petersen_gap

end

end Petersen
