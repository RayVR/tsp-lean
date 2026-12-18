import CapRepairs
import ThreeWalks
import SwitchPoint
import EvenExtension
import ToggleBoundary

/-!
# Three fixed tours with one or two reserve cycles

If each odd reserve cycle contains a switch, a common boundary exists.
Two switches at cross edges can give each part a cross edge.
The three tours are independent of the metric.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- With two Hamiltonian cycles, one switch suffices. Even order needs none. -/
theorem cycle_three_tours [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hcase : W.Nonempty ∨ Even (Fintype.card I)) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L A B p q u v := by
  obtain ⟨T, ht, hs, _⟩ := almost_full_boundary W hcase
  obtain ⟨P, hp⟩ := cap_alternation_compl A hcycleA T ht
  obtain ⟨Q, hq⟩ := cap_alternation_compl B hcycleB T ht
  obtain ⟨F, hf, hf'⟩ := cycle_repairs A B P hcycleA hcycleB
  exact three_fixed_tours r L hcover hL A B hcycleA p q u v W T P Q F hsw hstraight hs
    (fun f => (hp f).1) (fun f => (hq f).1)
    (connected_mono hf subset_union_left) (connected_mono hf' subset_union_left)

/-- Two switches in one reserve cycle can put cross edges in different parts. -/
theorem block_three_tours [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hc : ∀ i, Odd (univ.filter fun j => B.SameCycle i j).card →
      ∃ j ∈ W, B.SameCycle i j)
    {i j : I} (hiW : i ∈ W) (hjW : j ∈ W) (hij : i ≠ j)
    (hBij : B.SameCycle i j) (hi : g i ≠ g (A i)) (hj : g j ≠ g (A j)) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L A B p q u v := by
  obtain ⟨T, hs, ht⟩ := even_extension B W hc
  obtain ⟨T', P, Q, hs', hp, hq, hip, hjp⟩ :=
    toggle_boundary A B hcycleA W T hs ht hiW hjW hij hBij
  obtain ⟨F, hf, hf'⟩ := block_repairs A B P hcycleA g hblocks hi hj hip hjp
  exact three_fixed_tours r L hcover hL A B hcycleA p q u v W T' P Q F hsw hstraight
    hs' hp hq (connected_mono hf subset_union_left) (connected_mono hf' subset_union_left)

/-- Four cross edges ensure subtour feasibility for disjoint paths with distinct ends. -/
theorem block_point_three_tours
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hall : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (hfour : 4 ≤ (univ.filter fun i => g i ≠ g (A i)).card)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hc : ∀ i, Odd (univ.filter fun j => B.SameCycle i j).card →
      ∃ j ∈ W, B.SameCycle i j)
    {i j : I} (hiW : i ∈ W) (hjW : j ∈ W) (hij : i ≠ j)
    (hBij : B.SameCycle i j) (hi : g i ≠ g (A i)) (hj : g j ≠ g (A j)) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = portValue r c L A B p q u v) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
          (∀ a, c a a = 0) → (∀ a b d, c a d ≤ c a b + c b d) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  letI : Nonempty I := ⟨i⟩
  letI : Nontrivial V := ⟨⟨tip r L p i, tip r L p j, by
    intro he
    exact hdisj i j hij (tip_mem r L hL p i) (he.symm ▸ tip_mem r L hL p j)⟩⟩
  obtain ⟨x, hx, hv⟩ := exists_port_point r L hall hdisj hcover hL A B p q u v
    (end_balance p q u v W hsw hstraight) hA hB
    (two_blocks_cut_four A B g hblocks hcycleA hfour)
  obtain ⟨l₀, l₁, l₂, h₀, h₁, h₂, hcost⟩ := block_three_tours r L hcover hL A B hcycleA
    g hblocks p q u v W hsw hstraight hc hiW hjW hij hBij hi hj
  refine ⟨x, hx, hv, l₀, l₁, l₂, h₀, h₁, h₂, fun c hsym h0 ht => ?_⟩
  rw [hv c hsym]
  exact hcost c hsym h0 ht

/-- Three cross edges from switches suffice. All labels can be switches. -/
theorem three_cross_switches [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hc : ∀ i, Odd (univ.filter fun j => B.SameCycle i j).card →
      ∃ j ∈ W, B.SameCycle i j)
    (hthree : 3 ≤ (W.filter fun i => g i ≠ g (A i)).card) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L A B p q u v := by
  have hlt : (univ : Finset Bool).card < (W.filter fun i => g i ≠ g (A i)).card := by
    simpa using (show 2 < (W.filter fun i => g i ≠ g (A i)).card from hthree)
  obtain ⟨i, hi, j, hj, hij, hsame⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun a _ => mem_univ (g a))
  have hfixed (a : I) : decide (B.SameCycle i a) = decide (B.SameCycle i (B a)) := by
    exact decide_eq_decide.mpr ⟨Equiv.Perm.SameCycle.apply_right, Equiv.Perm.SameCycle.of_apply_right⟩
  have hBij : B.SameCycle i j := by
    have h := hblocks (fun a => decide (B.SameCycle i a)) hfixed i j hsame
    simpa [Equiv.Perm.SameCycle.rfl] using h
  obtain ⟨hiw, hi'⟩ := mem_filter.mp hi
  obtain ⟨hjw, hj'⟩ := mem_filter.mp hj
  exact block_three_tours r L hcover hL A B hcycleA g hblocks p q u v W hsw hstraight
    hc hiw hjw hij hBij hi' hj'

#print axioms three_cross_switches
#print axioms cycle_three_tours
#print axioms block_three_tours
#print axioms block_point_three_tours

end
end RailBridge
