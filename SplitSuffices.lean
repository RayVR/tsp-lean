import CoreWalkBudget
import CompactExact
import SplitMetric

/-!
# Split covers and half-integral subtour points

The reduction first gives a simple bipartite graph.
An Euler circuit gives one cyclic word with two occurrences of each label.
Contraction preserves the walk counts.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts LineCore TSPRealTours

/-- One bipartite instance suffices for all multiplicities. -/
theorem half_rotation_lift {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hd : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (R : Equiv.Perm (I × Bool)),
      Fintype.card I = 8 * Fintype.card V ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      Function.Injective (fun p ↦ s(p.1, (R p).1)) ∧
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) ∧
      (∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) ∧
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) ∧
      (∀ m B : ℕ, 2 * m ≤ 3 * B → (B ∈ edgeLoads R m ↔ WalkPacking x m (2 * B))) ∧
      (∀ k, CoreCover R k ↔ WalkBudget x k) := by
  obtain ⟨I,hI,dI,_,y,z,hcard,_,hy,hu,hz,_,_,hpush⟩ := Join.compact_walk_iff hn hx hd
  letI : Fintype I := hI
  letI : DecidableEq I := dI
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hden (i j) : ∃ m : ℕ, (2 : ℝ) * y i j = m := by
    rcases hu i j with h | h
    · exact ⟨0,by norm_num [h]⟩
    exact ⟨1,by norm_num [h]⟩
  obtain ⟨R,hR,hs,hv⟩ := half_support_single_rotation hy hden
  obtain ⟨hfour,hi,hc⟩ := rotation_support hy hu z hz R hR hv
  have hload (m B : ℕ) (h : 2 * m ≤ 3 * B) :
      B ∈ edgeLoads R m ↔ WalkPacking x m (2 * B) :=
    (walk_budget_iff_core hR hy hv).symm.trans (hpush m B h)
  exact ⟨I,hI,dI,R,by omega,hR,hi,⟨z,hc⟩,hs,hfour,hload,fun k =>
    (hload (3 * k) (2 * k) (by omega)).trans (walk_budget_scale x k).symm⟩

#print axioms half_rotation_lift

/-- All instances can have a common condition on the multiplicity. -/
theorem budgets_of_single_cycles (P : ℕ → Prop)
    (h : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p ↦ s(p.1, (R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      (∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) →
      ∃ k, P k ∧ CoreCover R k) :
    ∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∃ k, P k ∧ WalkBudget x k := by
  intro V _ _ hn x hx hd
  obtain ⟨I,hI,dI,R,hcard,hR,hi,hz,hs,h4,_,hpush⟩ := half_rotation_lift hn hx hd
  letI : Fintype I := hI
  letI : DecidableEq I := dI
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,hc⟩ := h I R hR hi hz hs h4
  exact ⟨k,hk,(hpush k).mp hc⟩

/-- Fixed walk counts on arbitrary half-integral points force the odd quotas.
A path with more than k steps detects the quotas for 3k walks. -/
theorem fixed_walks_iff_split {k : ℕ} (hk : 0 < k) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) → WalkBudget x k) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) → SplitCover R k) := by
  constructor
  · intro h I _ _ _ R hR h4
    let r : City I (k + 1) := (Classical.arbitrary I, 0)
    obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) r R hR h4
    have hn : 2 ≤ k + 1 := by omega
    have hw := h _ (rail_card r hn) x hx (uniform_rail_half hn hx hv)
    have hp := (walk_budget_iff_list_ports r (rails (k + 1)) (rails_nodup _)
      (fun _ _ => rails_disjoint _) (rails_cover _)
      (fun i => by rw [rails_length]; omega) hR hx hv).mp hw
    exact hp.split_of_long hR (fun i => by rw [rails_length]; omega)
  intro h
  intro V _ _ hn x hx hd
  obtain ⟨I,hI,dI,R,hcard,hR,hi,hz,hs,h4,_,hpush⟩ := half_rotation_lift hn hx hd
  letI : Fintype I := hI
  letI : DecidableEq I := dI
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact (hpush k).mp (h _ _ hR h4).core

#print axioms fixed_walks_iff_split

/-- A bound on each edge suffices for the cyclic test. -/
theorem split_iff_single_cycles :
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) →
      ∃ k, 0 < k ∧ SplitCover R k) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p ↦ s(p.1, (R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      (∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) →
      ∃ k, 0 < k ∧ CoreCover R k) := by
  constructor
  · intro h I _ _ _ R hR _ _ _ h4
    obtain ⟨k,hk,hc⟩ := h _ R hR h4
    exact ⟨k,hk,hc.core⟩
  intro h I _ _ _ R hR h4
  apply (split_cover_iff_metrics hR h4).mpr
  intro N
  let r : City I (N + 2) := (Classical.arbitrary I, 0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) r R hR h4
  have hn := rail_card r (by omega)
  obtain ⟨k,hk,hw⟩ := budgets_of_single_cycles (fun k => 0 < k) h _ hn x hx
    (uniform_rail_half (by omega) hx hv)
  exact ⟨N + 2,by omega,by omega,r,x,hx,hv,fun c hs hz _ ht => hw.metric hn r hk c hs hz ht⟩

/-- The half-integral metric bound is equivalent to the split condition
with some positive multiplicity for each core. -/
theorem half_integral_iff_split :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) →
      ∃ k, 0 < k ∧ SplitCover R k) := by
  constructor
  · intro h I _ _ _ R hR h4
    apply (split_cover_iff_metrics hR h4).mpr
    intro N
    let r : City I (N + 2) := (Classical.arbitrary I, 0)
    obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) r R hR h4
    exact ⟨N + 2,by omega,by omega,r,x,hx,hv,
      h _ (rail_card r (by omega)) r x hx (uniform_rail_half (by omega) hx hv)⟩
  intro h V _ _ hn r x hx hd c hs hz _ ht
  obtain ⟨k,hk,hw⟩ := budgets_of_single_cycles (fun k => 0 < k)
    (split_iff_single_cycles.mp h) _ hn x hx hd
  exact hw.metric hn r hk c hs hz ht

#print axioms split_iff_single_cycles
#print axioms half_integral_iff_split

/-- The two universal tests have the same fixed count. -/
theorem fixed_split_iff_single_cycles {k : ℕ} (hk : 0 < k) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) → SplitCover R k) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p ↦ s(p.1, (R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      (∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) → CoreCover R k) := by
  constructor
  · intro h I _ _ _ R hR _ _ _ h4
    exact (h _ R hR h4).core
  intro h
  apply (fixed_walks_iff_split hk).mp
  intro V _ _ hn x hx hd
  obtain ⟨q,rfl,hq⟩ := budgets_of_single_cycles (· = k)
    (fun I _ _ _ R hR hi hz hs h4 => ⟨k,rfl,h I R hR hi hz hs h4⟩) V hn x hx hd
  exact hq

#print axioms fixed_split_iff_single_cycles

end RailBridge.Subdivision
