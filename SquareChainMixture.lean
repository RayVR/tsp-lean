import SquareChainConnected
import SquareChainAverage
import RotationMixture
import FixedMetrics

/-!
# A metric-independent tour mixture on square chains

Two repair choices connect each matching state.
Their average obeys the four-thirds edge budget.
-/

namespace RailBridge.Subdivision

open Finset RailMixture TSPRealTours FractionalCuts

noncomputable section

variable {B X : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype X] [DecidableEq X] {n : ℕ}

private theorem square_chain_tour [Nontrivial X]
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (D : Finset (B ⊕ (B × Bool)))
    (hD : ∀ p : B × Bool,
      (if Sum.inl p.1 ∈ D then 1 else 0) +
        (if Sum.inr (R p) ∈ D then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D then 1 else 0) = (1 : ℕ))
    (s : Bool) (r : X) (L : (B × Fin n) × Bool → List X)
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hall : Connected
      (fun j : (((B × Fin n) × Bool) × Bool) =>
        (j.1, (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t j).1)) univ) :
    ∃ l, IsTour r l ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        let W := fun z => c (portCity r L z)
          (portCity r L (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t z))
        let A := fun p => W (sidePort (chainPerm (Nat.le_of_succ_le hn) R) t p false)
        let C := fun p => W (sidePort (chainPerm (Nat.le_of_succ_le hn) R) t p true)
        pathCost c r l r ≤
          (∑ p, (line c (L p) +
            if chainDouble hn R t D s p then line c (L p) else 0)) +
          ∑ p, ((if chainRow hn R t D s p then A p else 0) +
            (if chainCross hn R t D s p then C p else 0) +
            2 * (if chainRepair D s p then A p else 0)) := by
  let a := chainPerm (Nat.le_of_succ_le hn) R
  exact square_walk r L hcover hL a t
    (fun v => matchedChain D v.1) (chainDouble hn R t D s)
    (chainRow hn R t D s) (chainCross hn R t D s) (chainRepair D s)
    (by intro p; rfl)
    (chain_count hn R t D hD s)
    (chainCross_choice hn R t D hD s)
    (square_chain_connected hn R t D hD s hall)

theorem square_chain_mixture
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    {k : ℕ} (hk : 0 < k) (hcoverR : Cover (cubicRotation R) k)
    (t : (B × Fin n) × Bool → Bool) (r : X)
    (L : (B × Fin n) × Bool → List X)
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X) {x : X → X → ℝ}
    (hx : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) +
        portSum r L (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t) c / 2)
    (hall : Connected
      (fun j : (((B × Fin n) × Bool) × Bool) =>
        (j.1, (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t j).1)) univ) :
    EqualTours r x (2 * k) := by
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,hm,hd⟩ := hcoverR
  let J := Fin (3 * k)
  let w : J → ℝ := fun _ => 1 / (3 * k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw (j) : 0 ≤ w j := by dsimp [w]; positivity
  have hsum : (∑ j, w j) = 1 := by
    simp only [w, J, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hD (j) (p : B × Bool) :
      (if Sum.inl p.1 ∈ D j then 1 else 0) +
        (if Sum.inr (R p) ∈ D j then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D j then 1 else 0) = (1 : ℕ) := by
    simpa [Hits, cubicRotation, rotationSlots] using hm j (rotationSlots R (p, 0))
  have hb (e) : (∑ j, w j * if e ∈ D j then 1 else 0) = 1 / 3 := by
    unfold w
    rw [← mul_sum, ← sum_filter, sum_const, hd, nsmul_eq_mul]
    field_simp
    ring
  choose l hl he using fun z : J × Bool =>
    square_chain_tour hn R t (D z.1) (hD z.1) z.2 r L hcover hL hall
  let weight : J × Bool → ℝ := fun z => w z.1 / 2
  let σ : Fin (3 * (2 * k)) ≃ J × Bool := Fintype.equivOfCardEq (by simp [J]; ring)
  refine ⟨fun i => l (σ i), fun i => hl _, fun _ => by positivity, ?_, ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  intro c hc hz ht
  rw [show (∑ i, (1 / (3 * (↑(2 * k : ℕ) : ℝ))) * pathCost c r (l (σ i)) r) =
      ∑ z, weight z * pathCost c r (l z) r by
    rw [← σ.sum_comp (fun z => weight z * pathCost c r (l z) r)]
    apply sum_congr rfl
    intro i _
    simp only [weight,w]
    push_cast
    ring]
  let a := chainPerm (Nat.le_of_succ_le hn) R
  let W := fun z => c (portCity r L z) (portCity r L (squareCaps a t z))
  let A := fun p => W (sidePort a t p false)
  let C := fun p => W (sidePort a t p true)
  let term (j : J) (s : Bool) (p : (B × Fin n) × Bool) :=
    line c (L p) + (if chainDouble hn R t (D j) s p then line c (L p) else 0) +
      ((if chainRow hn R t (D j) s p then A p else 0) +
        (if chainCross hn R t (D j) s p then C p else 0) +
        2 * (if chainRepair (D j) s p then A p else 0))
  have hc0 (u v : X) : 0 ≤ c u v := by
    linarith only [hz u, hc u v, ht u v u]
  have hA (p : (B × Fin n) × Bool) : 0 ≤ A p := hc0 _ _
  have havg (p : (B × Fin n) × Bool) :
      (∑ j, ∑ s : Bool, w j / 2 * term j s p) ≤
        4 / 3 * (line c (L p) + (A p + C p) / 2) := by
    apply chain_average hn R t J w D hw hsum hb p
    intro j
    exact chainRow_budget hn R t (D j) (hD j) p (A p) (hA p)
  have hpath :
      (∑ z, weight z * pathCost c r (l z) r) ≤
        ∑ z, weight z * ∑ p, term z.1 z.2 p := by
    apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hw z.1) (by norm_num))
    simpa only [term, ← sum_add_distrib] using he z c hc hz ht
  have hcap : portSum r L (squareCaps a t) c = ∑ p, (A p + C p) :=
    sidePort_sum a t W
  rw [hx c hc, hcap]
  calc
    (∑ z, weight z * pathCost c r (l z) r) ≤
        ∑ z, weight z * ∑ p, term z.1 z.2 p := hpath
    _ = ∑ j, ∑ s : Bool, ∑ p, w j / 2 * term j s p := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
    _ = ∑ j, ∑ p, ∑ s : Bool, w j / 2 * term j s p := by
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = ∑ p, ∑ j, ∑ s : Bool, w j / 2 * term j s p := sum_comm
    _ ≤ ∑ p, 4 / 3 * (line c (L p) + (A p + C p) / 2) :=
      sum_le_sum fun p _ => havg p
    _ = 4 / 3 * ((∑ p, line c (L p)) + (∑ p, (A p + C p)) / 2) := by
      simp only [mul_add, sum_add_distrib, ← mul_sum]
      rw [← sum_add_distrib, ← sum_div]

#print axioms square_chain_mixture

end

end RailBridge.Subdivision
