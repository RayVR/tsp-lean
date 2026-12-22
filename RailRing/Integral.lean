import RailRing.Contract

/-!
# No increase in denominator for a ring of paths

If the slot weights have denominator q, a point in the tour hull is the exact mean of q tours.
The same tours give equality of costs for all signed symmetric cost tables.
-/

namespace RailRing
open Finset FractionalCuts TSPRealTours TourHull RailMixture
noncomputable section

variable {V : Type} {n q : ℕ} [NeZero n] {w : Flow n}
    {L : Fin n → List V}

theorem full_counts (hw : Balanced w 1)
    (hg : ∀ i a b, ∃ z : ℤ, (z:ℝ) = q * w i a b)
    (hmiss : ∀ f, Twisted f → 1 ≤ misses w f) :
    ∃ k : Word n → ℕ, (∑ u, k u) = q ∧
      ∀ i a b, load (fun u => k u) i a b = q * w i a b := by
  obtain ⟨p,hp,_,hs,he⟩ := (full_iff (A := ⊤) hw isClosed_univ
    (fun _ _ _ => AddSubgroup.mem_top _)).mpr hmiss
  let z : Flow n := fun i a b => q * w i a b
  have hb : Balanced z q := by
    refine ⟨fun i a b => mul_nonneg (Nat.cast_nonneg q) (hw.nonneg i a b),?_,?_⟩
    · intro i
      simp only [z, ← mul_sum, hw.slot, mul_one]
    · intro i a
      simp only [z, ← mul_sum, hw.state]
  have hp' (u : Word n) : 0 ≤ (q:ℝ) * p u := mul_nonneg (Nat.cast_nonneg q) (hp u)
  have hs' : (∑ u, (q:ℝ) * p u) = q := by rw [← mul_sum,hs,mul_one]
  have he' : load (fun u => q * p u) = z := by
    funext i a b
    simp only [z,← he,load, mul_sum,mul_assoc]
  obtain ⟨k,hk,hload⟩ := integral_laps hb hg hp' hs' he'
  exact ⟨k,by exact_mod_cast hk,fun i a b => by rw [hload]⟩

variable [Fintype V] [DecidableEq V]

theorem Rails.integral_tours (h : Rails L) (r : V) (hw : Balanced w 1)
    (hg : ∀ i a b, ∃ z : ℤ, (z:ℝ) = q * w i a b)
    (hx : table r L w ∈ convexHull ℝ (points r)) :
    ∃ tour : Fin q → List V, (∀ j, IsTour r (tour j)) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∑ j, pathCost c r (tour j) r) = q * objective c (table r L w) := by
  obtain ⟨k,hk,hload⟩ := full_counts hw hg ((h.hull_iff r hw).mp hx)
  choose t ht hcost using h.tour r
  have hcard : Fintype.card (Fin q) = Fintype.card (Σ u, Fin (k u)) := by
    simp [Fintype.card_sigma,hk]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun j => t (e j).1, fun j => ht _, fun c hc => ?_⟩
  have hs : (∑ u, (k u : ℝ)) = q := by exact_mod_cast hk
  calc
    _ = ∑ p : (Σ u, Fin (k u)), pathCost c r (t p.1) r :=
      Equiv.sum_comp e (fun p => pathCost c r (t p.1) r)
    _ = ∑ u, (k u:ℝ) * value r L (lap u) c := by
      rw [Fintype.sum_sigma]
      simp [hcost _ c hc]
    _ = _ := by
      rw [value_sum, table_objective _ _ _ hc, hs]
      simp only [hload, value, mul_add, mul_sum, mul_assoc]

#print axioms full_counts
#print axioms Rails.integral_tours

end
end RailRing
