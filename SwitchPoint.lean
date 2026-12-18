import SwitchBound
import TwoCapBound
import CombPieces

/-!
# A single tour mixture for rails with switches

The switch condition gives two incidences at each end. The two
cycles after contraction can each use an edge at this end.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]

private theorem end_pair (a b : Bool) (h : a ≠ b) (g : Bool → ℝ) :
    g a + g b = g false + g true := by
  cases a <;> cases b <;> simp_all [add_comm]

omit [Fintype I] [DecidableEq I] in
/-- The switch condition gives two occurrences of each endpoint. -/
theorem end_balance (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (i : I) (g : Bool → ℝ) :
    g (p i) + g (q i) + g (u i) + g (v i) = 2 * (g false + g true) := by
  classical
  by_cases hi : i ∈ W
  · obtain ⟨h₁, h₂⟩ := hsw i hi
    linarith only [end_pair _ _ h₁ g, end_pair _ _ h₂ g]
  obtain ⟨h₁, h₂, h₃⟩ := hstraight i hi
  rw [← h₁, ← h₂]
  linarith only [end_pair _ _ h₃ g]

/-- One tour mixture gives the four-thirds bound for each symmetric metric. -/
theorem switch_mixture [Fintype V] [DecidableEq V]
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hk : 3 ≤ Fintype.card I)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = portValue r c L A B p q u v) ∧
      ∃ T : V → V → V → ℝ,
        (∀ i a b, 0 ≤ T i a b) ∧ (∀ i a b, T i a b = T i b a) ∧
        (∀ i a, T i a a = 0) ∧ (∀ i a, T i i a = 0) ∧
        (∀ i, ∑ a, used T i a = 2 / 3) ∧
        residual (fun i j => 4 / 3 * x i j) T ∈ convexHull ℝ (points r) := by
  have hcard : 3 ≤ Fintype.card V := by
    have := card_ge_rails L hall hdisj hcover hL
    omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx, hval⟩ := exists_port_point r L hall hdisj hcover hL A B p q u v
    (end_balance p q u v W hsw hstraight) hA hB (two_cycle_cut A B hcycleA hcycleB)
  refine ⟨x, hx, hval, ?_⟩
  have hcost := (metric_detours_iff hcard r hx (4 / 3)).mp
  rw [show 2 * ((4 / 3 : ℝ) - 1) = 2 / 3 by norm_num] at hcost
  apply hcost
  intro c h0 hc hn ht
  by_cases hcase : W.Nonempty ∨ Even (Fintype.card I)
  case neg =>
    have ho (i : I) := hstraight i (fun hi => hcase (.inl ⟨i, hi⟩))
    have e₁ : q = p := funext fun i => (ho i).1.symm
    have e₂ : v = u := funext fun i => (ho i).2.1.symm
    let K (i : I) := if p i then (L i).reverse else L i
    have hK (i : I) : 2 ≤ (K i).length := by unfold K; split <;> simp [hL]
    have hcoverK (a : V) : ∃ i, a ∈ K i := by
      obtain ⟨i, hi⟩ := hcover a
      refine ⟨i, ?_⟩
      unfold K
      split <;> simp [hi]
    have hcostK (i : I) : line c (K i) = line c (L i) := by
      unfold K
      split <;> simp [line_reverse c hc]
    have eH (i : I) : H r K i = tip r L p i := by
      cases hp : p i <;> simp [H, D, K, tip, hp, List.headD_eq_head?]
    have eD (i : I) : D r K i = tip r L u i := by
      have hne := (ho i).2.2
      cases hp : p i <;> cases hu : u i <;>
        simp_all only [hp, hu, ne_eq, not_true_eq_false] <;>
        simp [H, D, K, tip, hp, hu, List.headD_eq_head?]
    have evalK : cycleValue r c K A B = objective c x := by
      rw [hval c hc, e₁, e₂]
      simp only [cycleValue, portValue, hcostK, eH, eD]
    obtain ⟨a, l, hl, hle⟩ :=
      two_cap_tour r K hcoverK hK A B hcycleA hcycleB hk c hc h0 hn ht
    obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
    refine ⟨z, points_reanchor hz, ?_⟩
    rw [heq c hc]
    rw [evalK] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (objective_nonneg_of_entries hx hn))
    unfold excess
    linarith only [cap_factor_le_third (k := Fintype.card I) (by exact_mod_cast hk)]
  obtain ⟨a, l, hl, hle⟩ :=
    switch_tour r L hcover hL A B hcycleA hcycleB hk p q u v W hsw hstraight hcase c hc h0 hn ht
  obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
  refine ⟨z, points_reanchor hz, ?_⟩
  rw [heq c hc, hval c hc]
  apply hle.trans
  let C := ∑ j, c (ports r L A B p q u v j).1 (ports r L A B p q u v j).2
  have hC : 0 ≤ C := sum_nonneg (fun _ _ => hn _ _)
  have hval' : portValue r c L A B p q u v = (∑ i, line c (L i)) + C / 2 := by
    simp only [C, portValue, Fintype.sum_prod_type, Fintype.sum_bool, ports,
      Bool.false_eq_true, if_false, if_true]
    rw [add_comm (∑ i, c (tip r L u i) _)]
  rw [hval']
  let n := (((Fintype.card I + 1) / 2 : ℕ) : ℝ)
  change 4 / 3 * (∑ i, line c (L i)) + (2 / 3 - 1 / (6 * n)) * C ≤ _
  have hn' : 0 ≤ n := by unfold n; positivity
  linarith only [mul_nonneg (show 0 ≤ 1 / (6 * n) by positivity) hC]

#print axioms switch_mixture

end
end RailBridge
