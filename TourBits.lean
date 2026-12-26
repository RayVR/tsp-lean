import LaneMetric
import LaneChoices

/-!
# No fixed number of data bits gives the exact tour cost

For each budget k, one metric works against all balanced labels with k bits.
The subtour point is half integral and optimal. The full tour cost exceeds
every projected value, even for arbitrary affine maps.
The same point admits low cost tours for all metrics.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts TSPRealTours Transport

variable {K : Type} [Fintype K] [DecidableEq K]

def price (K : Type) [Fintype K] [DecidableEq K] := charge (tri (straight K)) (tri (alternate K))

def base (K : Type) [Fintype K] [DecidableEq K] := point (tri (straight K)) (tri (alternate K))

theorem city_count (K : Type) [Fintype K] :
    Fintype.card (City K) = 9 * (Fintype.card K + 1) * (2 * Fintype.card K ^ 2 + 1) := by
  simp only [City,Time,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  ring

private theorem common_links (h : 4 ≤ Fintype.card K) :
    ∃ a : City K → K, Links (tri (straight K)) (tri (alternate K)) a ∧
      Links (tri (alternate K)) (tri (straight K)) a := by
  haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card K by omega)
  obtain ⟨u⟩ := (inferInstance : Nonempty K)
  exact ⟨_,tri_links (links_straight (clock_links u)),tri_links (links_bent (clock_links u))⟩

theorem optimal_base (h : 4 ≤ Fintype.card K) : IsLPOptimum (price K) (base K) := by
  obtain ⟨a,h₁,h₂⟩ := common_links h
  exact charge_optimal (tri_ne _) (tri_ne _)
    (point_feasible (tri_ne _) (tri_ne _) h₁ h₂ h)

theorem common_tours (h : 4 ≤ Fintype.card K) (r : City K) :
    ∃ l : Bool × K → List (City K), (∀ t, IsTour r (l t)) ∧ ∀ c : City K → City K → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) → (∀ i j t, c i t ≤ c i j + c j t) →
      (∑ t, pathCost c r (l t) r) ≤ 2 * (Fintype.card K + 2 : ℝ) * objective c (base K) := by
  obtain ⟨a,h₁,h₂⟩ := common_links h
  exact linked_tours h₁ h₂ r

theorem price_lower (h : 4 ≤ Fintype.card K) (ho : Odd (Fintype.card K))
    {r : City K} {l : List (City K)} (ht : IsTour r l) :
    (Fintype.card (City K) : ℝ) + 1 ≤ pathCost (price K) r l r := by
  have h₁ : 4 ≤ Fintype.card (City K) := by
    rw [city_count]
    nlinarith [Nat.zero_le (Fintype.card K ^ 2),Nat.zero_le (Fintype.card K ^ 3)]
  have h₂ : Even (Fintype.card (City K)) := by
    rw [city_count]
    exact ((ho.add_odd (by decide : Odd 1)).mul_left _).mul_right _
  have ha : Odd (2 * Fintype.card (K × K) + 1) := ⟨_,rfl⟩
  have hb := Nat.Odd.sub_even (by omega : 2 ≤ Fintype.card K) ho (by decide : Even 2)
  have hg : change K ^ (3 * (Fintype.card K - 2)) = 1 := fiber_power change_power
  exact tour_lower ((by decide : Odd 3).mul ha) ((by decide : Odd 3).mul hb)
    (tri_power (clock_power K)) (bent_power _ hg) h₁ h₂ ht

theorem projected_upper {I J : Type} [Fintype I] [DecidableEq I]
    (hn : 2^Fintype.card I * (2^Fintype.card I + 1) < Fintype.card K)
    {d : City K → I → 𝔽} (hd : ∑ v, d v = 0)
    {L : AddGroupSeminorm (J → 𝔽)} {X : City K → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)}
    (hs : Short (price K) L X) : L (∑ v, (X v).linear (d v)) ≤ Fintype.card (City K) := by
  obtain ⟨R,hR,hr,hb⟩ := city_choice hd hn
  exact charge_bound hR hr hb hs

/-- The number of letters for a budget of k bits per city. -/
def width (k : ℕ) : ℕ := 2^k * (2^k + 1) + 7

/-- The number of cities grows at most exponentially in the bit budget. -/
theorem size_bound (k : ℕ) : Fintype.card (City (Fin (width k))) ≤ 2^(6*k+14) := by
  rw [city_count,Fintype.card_fin,pow_add,mul_comm 6,pow_mul]
  have h : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold width
  generalize 2^k = n at *
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  rw [hm]
  ring_nf
  omega

/-- The metric and the LP point precede all choices of labels, maps and lengths. -/
theorem adaptive_gap (k : ℕ) :
    ∃ c x : City (Fin (width k)) → City (Fin (width k)) → ℝ,
      (∀ v w, c v w = c w v) ∧ (∀ v, c v v = 0) ∧ (∀ v w, 0 ≤ c v w) ∧
      (∀ v w, v ≠ w → c v w = 1 ∨ c v w = 2) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
      IsLPOptimum c x ∧ (∀ i j, ∃ m : ℕ, 2 * x i j = (m:ℝ)) ∧
      objective c x = Fintype.card (City (Fin (width k))) ∧
      (∀ r l, IsTour r l → objective c x + 1 ≤ pathCost c r l r) ∧
      (∀ (d : City (Fin (width k)) → Fin k → 𝔽), (∑ v, d v) = 0 →
        ∀ (J : Type) (L : AddGroupSeminorm (J → 𝔽))
          (X : City (Fin (width k)) → (Fin k → 𝔽) →ᵃ[𝔽] (J → 𝔽)),
          Short c L X → L (∑ v, (X v).linear (d v)) ≤ objective c x) ∧
      ∀ r, ∃ l : Bool × Fin (width k) → List (City (Fin (width k))),
        (∀ t, IsTour r (l t)) ∧ ∀ c' : City (Fin (width k)) → City (Fin (width k)) → ℝ,
        (∀ i j, c' i j = c' j i) → (∀ i, c' i i = 0) → (∀ i j t, c' i t ≤ c' i j + c' j t) →
        (∑ t, pathCost c' r (l t) r) ≤ 2 * ((width k : ℝ) + 2) * objective c' x := by
  let K := Fin (width k)
  have hn : Fintype.card K = width k := Fintype.card_fin _
  have h : 4 ≤ Fintype.card K := by rw [hn,width]; omega
  have ho : Odd (Fintype.card K) := by
    rw [hn,width]
    exact (Nat.even_mul_succ_self _).add_odd (by decide)
  have he : objective (price K) (base K) = Fintype.card (City K) :=
    charge_cost (tri_ne _) (tri_ne _)
  refine ⟨price K,base K,charge_symm _ _,charge_self _ _,charge_nonneg _ _,
    fun _ _ => charge_pair _ _,charge_triangle _ _,optimal_base h,point_half _ _,he,?_,?_,?_⟩
  · intro r l hl
    rw [he]
    exact price_lower h ho hl
  · intro d hd J L X hs
    rw [he]
    exact projected_upper (by rw [hn,width,Fintype.card_fin]; omega) hd hs
  intro r
  simpa only [hn] using common_tours h r

#print axioms common_tours
#print axioms size_bound
#print axioms adaptive_gap

end
end RailBridge.Lanes
