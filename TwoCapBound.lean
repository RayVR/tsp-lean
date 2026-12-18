import CapWalk
import CapCost
import RailLower
import DirectedPrice
import MetricDetours

/-!
# Rails between two cycles

Each path has unit weights. The edges on the two end cycles have weight one half.
The cycles can have different orders. A mixture of tours attains a factor
at most four thirds for each symmetric metric on these cities.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

noncomputable section

variable {V I : Type} [Fintype I] [DecidableEq I]

private theorem through_choice (R : I → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hk : 3 ≤ Fintype.card I) :
    ∃ T : Finset I, Even T.card ∧ Fintype.card I ≤ T.card + 1 ∧
      (Fintype.card I : ℝ) * (∑ i ∈ Tᶜ, R i) ≤ ∑ i, R i := by
  by_cases he : Even (Fintype.card I)
  · refine ⟨univ, by simpa, by simp, ?_⟩
    simpa using (sum_nonneg (s := univ) (f := R) (fun i _ => hR i))
  have hne : (univ : Finset I).Nonempty :=
    card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨i, _, hmin⟩ := exists_min_image univ R hne
  refine ⟨univ.erase i, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem (mem_univ i), card_univ, Nat.even_iff]
    rw [Nat.even_iff] at he
    omega
  · rw [card_erase_of_mem (mem_univ i), card_univ]
    omega
  · have hcomp : (univ.erase i : Finset I)ᶜ = {i} := by ext; simp
    rw [hcomp, sum_singleton]
    simpa using (sum_le_sum (s := univ) (f := fun _ => R i) hmin)

/-- An upper bound on the excess above one. -/
def excess (k : ℝ) : ℝ := max (1 / k) (k / (3 * k + 2))

/-- Each metric has a tour at the cycle bound. -/
theorem two_cap_tour [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hk : 3 ≤ Fintype.card I)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ (1 + excess (Fintype.card I)) * cycleValue r c L A B := by
  classical
  obtain ⟨a, l, hl, hmin⟩ := DirectedGap.tour_minimum c
  refine ⟨a, l, hl, ?_⟩
  let m := pathCost c a l a
  let R := ∑ i, line c (L i)
  let w := fun e => c (contact r L A B e).1 (contact r L A B e).2
  have hw (e : Bool × I) : 0 ≤ w e := hn _ _
  have hpos (i : I) : 0 ≤ line c (L i) := by
    have hi := sum_railEdges L c {i}
    rw [sum_singleton] at hi
    rw [← hi]
    exact sum_nonneg fun e _ => by split <;> [exact hn _ _; exact le_rfl]
  obtain ⟨T, heven, hcard, hratio⟩ := through_choice _ hpos hk
  have hloc (e : Bool × I) : (contact r L A B e).1 ∈ L (capEnds A B e).1 ∧
      (contact r L A B e).2 ∈ L (capEnds A B e).2 := by
    rcases e with ⟨_|_, i⟩
    · exact ⟨H_mem r L hL i, H_mem r L hL (A i)⟩
    · exact ⟨D_mem r L hL i, D_mem r L hL (B i)⟩
  have bound (U : Finset I) (S : Finset (Bool × I)) (hs : Matches A B U S) :
      m ≤ R + (∑ i ∈ Uᶜ, line c (L i)) + (∑ e ∈ S, w e) + 2 * fee (capEnds A B) w S := by
    apply walk_bound c hc h0 hn ht r L hcover hL (capEnds A B) (contact r L A B)
      hloc (cap_connected A B hcycleA) m hmin U S
    intro f
    refine Eq.trans ?_ (hs (fun i => f (H r L i)) (fun i => f (D r L i)))
    apply sum_congr rfl
    rintro ⟨_|_, i⟩ _
    · rfl
    · rfl
  obtain ⟨F, hFC, h₁⟩ := cap_pattern_bound A B hcycleA hcycleB hk w hw
    m (R + ∑ i ∈ Tᶜ, line c (L i)) T heven hcard (bound T)
  have h₂ := cap_empty_bound A B hcycleA hcycleB w hw m R (by
    intro S hS
    simpa only [compl_empty, two_mul, R, w] using (bound ∅ S hS))
  have val : cycleValue r c L A B = R + (∑ e, w e) / 2 := by
    simp only [cycleValue, R, w, Fintype.sum_prod_type, Fintype.sum_bool, contact,
      Bool.false_eq_true, if_true, if_false]
    rw [add_comm (∑ i, c (D r L i) _)]
  rw [val]
  have hn₁ : 1 ≤ (Fintype.card I + 1) / 2 := by omega
  have hn₂ : 2 * ((Fintype.card I + 1) / 2) ≤ Fintype.card I + 1 := by omega
  exact cap_cost_bound (by exact_mod_cast hk) (by exact_mod_cast hn₁)
    (by exact_mod_cast hn₂) (sum_nonneg fun i _ => hpos i)
    (sum_nonneg fun e _ => hw e) hratio hFC h₁ h₂

/-- A single array and a single mixture suffice for all metrics. -/
theorem two_cap_mixture [Fintype V] [DecidableEq V]
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hk : 3 ≤ Fintype.card I) :
    let s := excess (Fintype.card I)
    s ≤ 1 / 3 ∧ (3 < Fintype.card I → s < 1 / 3) ∧
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = cycleValue r c L A B) ∧
      ∃ T : V → V → V → ℝ,
        (∀ v a b, 0 ≤ T v a b) ∧ (∀ v a b, T v a b = T v b a) ∧
        (∀ v a, T v a a = 0) ∧ (∀ v a, T v v a = 0) ∧
        (∀ v, ∑ a, used T v a = 2 * s) ∧
        residual (fun i j => (1 + s) * x i j) T ∈ convexHull ℝ (points r) := by
  intro s
  have hcard : 3 ≤ Fintype.card V := by
    have := card_ge_rails L hall hdisj hcover hL
    omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx, hval⟩ :=
    exists_cycle_point r L hall hdisj hcover hL A B hA hB hcycleA hcycleB
  refine ⟨cap_factor_le_third (by exact_mod_cast hk),
    fun h => cap_factor_lt_third (by exact_mod_cast h), x, hx, hval, ?_⟩
  have hcost := (metric_detours_iff hcard r hx (1 + s)).mp
  rw [show 1 + s - 1 = s by ring] at hcost
  apply hcost
  intro c h0 hc hn ht
  obtain ⟨a, l, hl, hle⟩ :=
    two_cap_tour r L hcover hL A B hcycleA hcycleB hk c hc h0 hn ht
  obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
  refine ⟨z, points_reanchor hz, ?_⟩
  rw [heq c hc, hval c hc]
  exact hle

#print axioms two_cap_mixture

#print axioms two_cap_tour

end
end RailBridge
