import CapTriangleShores
import RationalSplitCover

/-!
# Gaps on tight chains

If no union is tight at the selected minimum, a gap persists on all
sufficiently long uniform rails with the same rotation. These points are extreme.
-/

namespace TightChain
open Finset FractionalCuts RailBridge RailBridge.Paired TSPRealTours
open RailBridge.Subdivision RailBridge.Subdivision.LineCore

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)}

theorem gaps_on_long_rails [Nonempty I]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (ho : ∀ p, ∃ n : ℕ, Odd n ∧ (R ^ n) p = p)
    (hb : ¬ ∃ k, 0 < k ∧ SplitCover R k) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∀ a : City I n,
      ∃ z : City I n → City I n → ℝ, Value a R z ∧
        z ∈ Set.extremePoints ℝ {w | SubtourFeasible w} ∧
        (∀ u v, z u v = 0 ∨ z u v = 1/2 ∨ z u v = 1) ∧
        ∃ d : City I n → City I n → ℝ, (∀ u v, d u v = d v u) ∧ (∀ u, d u u = 0) ∧
          (∀ u v, 0 ≤ d u v) ∧ (∀ u v w, d u w ≤ d u v + d v w) ∧
          ∀ l, IsTour a l → 4/3 * objective d z < pathCost d a l a := by
  rw [split_cover_iff_metrics hR h4] at hb
  push_neg at hb
  obtain ⟨N,hN⟩ := hb
  refine ⟨max N 2,?_⟩
  intro n hn a
  obtain ⟨z,hz,hv⟩ := uniform_rail_point (by omega) a R hR h4
  obtain ⟨he,hh⟩ := rail_extreme (by omega) (rail_card a (by omega)) ho hz hv
  exact ⟨z,hv,he,hh,hN n (by omega) (by omega) a z hz hv⟩

variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
  [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
  {x c : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- A strict gap at a real point leaves a tight union or a fixed odd rotation
with no split cover. The extreme point preserves the initial tight cuts. -/
theorem chain_gap (hn : 4 ≤ Fintype.card I) (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hg : ∀ l, IsTour r l → 4/3 * objective c x < pathCost c r l r) :
    ∃ y ∈ Set.extremePoints ℝ {w | SubtourFeasible w}, objective c y ≤ objective c x ∧
      (∀ u v, 0 < y u v → 0 < x u v) ∧
      (∀ T, cutWeight x T = 2 → cutWeight y T = 2) ∧
      ((∃ S : Finset I, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ cutWeight y (armUnion W S) = 2) ∨
        ∃ Q : Equiv.Perm (I × Bool), (∀ p, p.1 ≠ (Q p).1) ∧
          (∀ p q, 2 * portWeight legPort y p q =
            (if Q p = q then 1 else 0) + (if Q q = p then 1 else 0)) ∧
          (∀ f : I → Bool, PathSubtour.Nonconstant f →
            4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (Q p).1).card) ∧
          SixCuts (fun p => (p.1,(Q p).1)) ∧
          (∀ p, ∃ n : ℕ, Odd n ∧ (Q ^ n) p = p) ∧
          (¬ ∃ k, 0 < k ∧ SplitCover Q k) ∧ ¬ TriangleCharges Q ∧
          ∃ f : I → Bool,
            6 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (Q p).1).card ∧
            (∀ p, f p.1 = f (Q p).1 ∨ f (Q.symm p).1 = f p.1) ∧
            ∀ p, ∃ q, Q.SameCycle p q ∧ ∀ b : Bool,
              f q.1 = f (Q (q.1,b)).1 ∧ f q.1 = f (Q.symm (q.1,b)).1) := by
  obtain ⟨y,hy,hc',hsup,hcut,hu⟩ := tight_union_or_four_regular hn hx ht c
  refine ⟨y,hy,hc',hsup,hcut,?_⟩
  rcases hu with h | ⟨hs,_⟩
  · exact Or.inl h
  obtain ⟨Q,hQ,hw,h4,h6,ho,hl⟩ := strict_chain_split hn hy
    (fun i w => hcut _ (ht i w)) hs
  suffices hb : ¬ ∃ k, 0 < k ∧ SplitCover Q k by
    obtain ⟨f,hf,he,ha⟩ := cut_of_no_cover hQ h4 (rotation_no_two hn hQ h4 h6)
      (by rintro ⟨k,hk,_,h⟩; exact hb ⟨k,hk,h.splitCover⟩)
    haveI : Nonempty I := ⟨r.1⟩
    have ht' : ¬ TriangleCharges Q := fun h =>
      hb (cover_of_triangle_charges hQ h4 (rotation_no_two hn hQ h4 h6) h)
    exact Or.inr ⟨Q,hQ,hw,h4,h6,ho,hb,ht',f,six_changes hQ h6 hf he,he,fun p => ha p (ho p)⟩
  rintro ⟨k,hk,h⟩
  have hcard : 3 ≤ Fintype.card (Σ i, W i) := by
    have hh := Fintype.card_le_of_injective (fun i => (⟨i,⊥⟩ : Σ i, W i))
      (fun _ _ h => congrArg Sigma.fst h)
    omega
  obtain ⟨l,h₁,h₂⟩ := (hl k h).metric hcard r hk c hc hz htri
  linarith [hg l h₁]

variable [∀ i, Nontrivial (W i)]

/-- For triangle ports, the two upper contacts can occur at different cities. -/
theorem triangle_chain_tours (hn : 3 ≤ Fintype.card (Σ i, W i)) (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) (hR : ∀ p, p.1 ≠ (R p).1)
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0))
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ k, 0 < k ∧ WalkBudget x k ∧ EqualTours r x k := by
  obtain ⟨k,hk,hs⟩ := exists_split_cover R hR (rotation_four hx hw) htri
  have hb := walk_budget_of_chain_split hx hi ht hw hs
  exact ⟨k,hk,hb,hb.equalTours hn r hk⟩

/-- A cycle of length L can contain at most floor(L/4) pairs of cut edges.
If the sum of these bounds is at most two, the quotient stays connected. -/
theorem short_cycle_chain_tours (hn : 4 ≤ Fintype.card I) (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) (hR : ∀ p, p.1 ≠ (R p).1)
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0))
    (h6 : SixCuts (fun p => (p.1,(R p).1)))
    {V : Type} [Fintype V] [DecidableEq V]
    (site : I × Bool → V) (hs : ∀ i j, site i = site j ↔ R.SameCycle i j)
    (hl : (∑ v, (univ.filter fun p => site p = v).card / 4) ≤ 2) :
    ∃ k, 0 < k ∧ WalkBudget x k ∧ EqualTours r x k := by
  have h4 := rotation_four hx hw
  obtain ⟨k,hk,_,h⟩ := cover_of_cycle_lengths hR h4 (rotation_no_two hn hR h4 h6)
    site hs (.inr ⟨hl,h6⟩)
  have hb := walk_budget_of_chain_split hx hi ht hw h.splitCover
  have hc : 3 ≤ Fintype.card (Σ i, W i) := by
    have hh := Fintype.card_le_of_injective (fun i => (⟨i,⊥⟩ : Σ i, W i))
      (fun _ _ h => congrArg Sigma.fst h)
    omega
  exact ⟨k,hk,hb,hb.equalTours hc r hk⟩

/-- The cut test permits an arbitrary number of long cycles.
The list satisfies the edge bounds before the metric shortcuts. -/
theorem charged_chain_tours (hn : 3 ≤ Fintype.card (Σ i, W i)) (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) (hR : ∀ p, p.1 ≠ (R p).1)
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0))
    (h2 : ∀ p, R (R p) ≠ p) (hc : TriangleCharges R) :
    ∃ k, 0 < k ∧ WalkBudget x k ∧ EqualTours r x k := by
  haveI : Nonempty I := ⟨r.1⟩
  obtain ⟨k,hk,h⟩ := cover_of_triangle_charges hR (rotation_four hx hw) h2 hc
  have hb := walk_budget_of_chain_split hx hi ht hw h
  exact ⟨k,hk,hb,hb.equalTours hn r hk⟩

#print axioms charged_chain_tours
#print axioms short_cycle_chain_tours
#print axioms triangle_chain_tours
#print axioms chain_gap
#print axioms gaps_on_long_rails
end
end TightChain
