import ConditionalCuts
import DirectedSimple
import DirectedPrice
import DirectedMinimum

/-!
# A one-round gap on the Charikar–Goemans–Karloff metrics

The matrix has first moment `3/5` on each network arc and zero elsewhere.
The ratio compares the minimum tour cost with the minimum cost of a protected point.
The balanced asymmetric formulation is the subject of Watson's question in CJTCS 2014, Article 1, Section 4.
-/

namespace DirectedGap
open TSPRealTours

variable {r : ℕ} [NeZero r]

theorem network_protected (hr : 6 ≤ r) (k : ℕ) (c : Vertex r k → Vertex r k → ℝ) :
    ∃ x, Protected x ∧
      (∀ e, x (network r k e).1 (network r k e).2 = 3/5) ∧
      (∀ u v, (¬∃ e, (network r k e).1 = u ∧ (network r k e).2 = v) → x u v = 0) ∧
      (∑ u, ∑ v, c u v * x u v) = (3/5:ℝ) * ∑ e, c (network r k e).1 (network r k e).2 := by
  classical
  letI : Nonempty (Arc r k) := ⟨.inl (false,0)⟩
  apply exists_protected (fun e => (network r k e).1) (fun e => (network r k e).2)
    (network_injective hr k) (network_ne hr k) (moment r k)
    (moment_symm r k hr) (moment_diag r k)
    (fun e f => (moment_bounds r k e f).1) (fun e f => (moment_bounds r k e f).2)
  · intro e b x
    cases b
    · exact moment_flux hr k e false x
    · exact moment_flux hr k e true x
  · intro e b x
    cases b
    · exact moment_variation hr k e false x
    · exact moment_variation hr k e true x

/-- The metric is the shortest path closure of `L` with `k+2` levels and branching factor `r`. -/
def WatsonGap (r k : ℕ) [NeZero r] (ratio : ℝ) : Prop :=
  ∃ c : Vertex r k → Vertex r k → ℝ,
    (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
    (∀ u v z, c u z ≤ c u v + c v z) ∧
    (∀ u v, ∃ d, route (network r k) (length r k) u v d ∧ c u v = d) ∧
    (∀ u v d, route (network r k) (length r k) u v d → c u v ≤ d) ∧
    ∃ a l x, IsTour a l ∧
      (∀ b q, IsTour b q → pathCost c a l a ≤ pathCost c b q b) ∧
      Protected x ∧ 0 < (∑ u, ∑ v, c u v * x u v) ∧
      (∀ y, Protected y → (∑ u, ∑ v, c u v * x u v) ≤ ∑ u, ∑ v, c u v * y u v) ∧
      ratio < pathCost c a l a / (∑ u, ∑ v, c u v * x u v)

theorem finite_gap (hr : 6 ≤ r) (k : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hp : α * (3/5) * (2*((k:ℝ)+2)*(r+1)) < 2*((k:ℝ)+2)*(r-1)-r) :
    WatsonGap r k α := by
  classical
  letI : Nontrivial (Vertex r k) :=
    ⟨⟨(0,.inl false), (0,.inl true), by simp⟩⟩
  obtain ⟨c,h0,h1,htri,hroute,hmin,hsum,hlower⟩ :=
    network_metric hr k ⟨_, network_spanning hr k⟩
  obtain ⟨y,hy,_,_,hycost⟩ := network_protected hr k c
  obtain ⟨x,hx,hpos,hbest⟩ := protected_minimum c h0 h1 ⟨y,hy⟩
  obtain ⟨a,l,ht,htmin⟩ := tour_minimum c
  refine ⟨c,h0,h1,htri,hroute,hmin,a,l,x,ht,htmin,hx,hpos,hbest,(lt_div_iff₀ hpos).2 ?_⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  calc
    _ ≤ α * (∑ u, ∑ v, c u v * y u v) := mul_le_mul_of_nonneg_left (hbest y hy) hα
    _ = α * (3/5) * ∑ e, c (network r k e).1 (network r k e).2 := by rw [hycost, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hα (by norm_num))
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ _ := hlower a l ht

/-- The gap at width 120 and depth 6 is more than three halves. -/
theorem above_three_halves : WatsonGap 120 4 (3/2) := by
  apply finite_gap (by decide) _ (by norm_num)
  norm_num

/-- For all sufficiently large depths and widths the gap is more than `5/3 - ε`. -/
theorem watson_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r k : ℕ) [NeZero r], N ≤ r → N ≤ k → WatsonGap r k (5/3-ε) := by
  let α := max 0 (5/3-ε)
  have ha : α * (3/5) < 1 := by
    unfold α
    rcases le_total 0 (5/3-ε) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; norm_num
  obtain ⟨N,hN,hprice⟩ := ratio_threshold _ ha
  refine ⟨N,?_⟩
  intro r k _ hr hk
  have hr' := hN.trans hr
  obtain ⟨h₁,h₂⟩ := hprice r k hr hk
  have hp := price_ratio (r := r) (k := k) hr' h₁ h₂
  rw [← mul_assoc] at hp
  have hpos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hh := lt_of_mul_lt_mul_right hp (show 0 ≤ (r:ℝ)^(k+1) by positivity)
  obtain ⟨c,h0,h1,htri,hroute,hmin,a,l,x,ht,htmin,hx,hxp,hbest,hg⟩ :=
    finite_gap hr' k (le_max_left _ _) hh
  exact ⟨c,h0,h1,htri,hroute,hmin,a,l,x,ht,htmin,hx,hxp,hbest,(le_max_right _ _).trans_lt hg⟩

#print axioms network_protected
#print axioms above_three_halves
#print axioms watson_gap

end DirectedGap
