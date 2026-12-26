import PathPieces
import SparseMetric

/-!
# Equal open paths on a square number of cities

At selected square orders, ask for a partition into short paths. Permit one unit
of extra cost per city. This test gives the exact metric bound.
-/

namespace RailBridge.Layers

open FractionalCuts CutObjectives TSPRealTours PathMinimum
noncomputable section

/-- Each positive integer divides at least one tested side length.
At side p, partition p² cities into p paths on p vertices each. -/
def PathTest (ρ : ℝ) (d : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ p : ℕ, q ≤ p ∧ q ∣ p ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = p * p →
    ∀ x : V → V → ℝ, SubtourFeasible x → (∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ)) →
    ∀ z : V → Bool, (∀ i j, z i = z j → x i j = 0) →
    ∀ f : V → V → ℕ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
    (∀ i j, i ≠ j → 0 < f i j) → (∀ i j l, f i l ≤ f i j + f j l) →
    (∀ i j, f i j ≤ p+1) →
    ∃ P : List (List V), PathMinimum.Partition P p p ∧
      (P.map (listCost (fun i j => (f i j : ℝ)))).sum ≤
        ρ * objective (fun i j => (f i j : ℝ)) x + (p : ℝ) * p

private theorem close_budget {p m n q : ℝ} (hn : m * n = p * p) (hp : 1 ≤ p)
    (hq : 0 < q) (hl : 3 * q ≤ p) :
    p * p + p * (p + 1) ≤ p * m * n / q := by
  rw [mul_assoc p m n, hn, le_div_iff₀ hq]
  have h := mul_le_mul_of_nonneg_left hl (sq_nonneg p)
  have h' := mul_le_mul_of_nonneg_left hp (show 0 ≤ p * q by positivity)
  linarith only [h,h']

/-- A path partition can ignore the anchors, the order of the paths and all closing edges. -/
theorem sparse_of_paths {ρ : ℝ} {d : ℕ} (H : PathTest ρ d) : SparseTest ρ d := by
  intro n hn q hq
  have hqn : 3 * q ≤ n * q := Nat.mul_le_mul_right _ hn
  obtain ⟨p,hp,hdiv,h⟩ := H (n*q) (by omega)
  obtain ⟨s,hs⟩ := dvd_trans (dvd_mul_right n q) hdiv
  let m := p * s
  have hm : m * n = p * p := by
    unfold m
    rw [mul_assoc,mul_comm s n,← hs]
  have hq' : q ≤ m := by
    have hpos : 0 < s := Nat.pos_of_mul_pos_left (a := n) (by rw [← hs]; omega)
    exact le_trans (by omega : q ≤ p) (Nat.le_mul_of_pos_right _ hpos)
  refine ⟨p,m,by omega,hq',?_⟩
  intro V _ _ hv r y hy hu _ z hz f fs fd fp ft fb _
  have hcard : Fintype.card (Fin m × V) = p * p := by
    rw [Fintype.card_prod,Fintype.card_fin,hv,hm]
  obtain ⟨P,hP,hcost⟩ := h _ hcard y hy hu z hz f fs fd fp ft fb
  have hb (i j) : (f i j : ℝ) ≤ p + 1 := by exact_mod_cast fb i j
  obtain ⟨l,hl,he⟩ := tour_of_pieces hP (fun i j => Nat.cast_nonneg _) (by positivity) hb r
  refine ⟨l,hl,he.trans ?_⟩
  have he' := close_budget (p := (p:ℝ)) (n := n) (m := m) (q := q)
    (by exact_mod_cast hm) (by exact_mod_cast (show 1 ≤ p by omega))
    (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hqn.trans hp)
  exact (add_le_add_right hcost _).trans (by rw [add_assoc]; exact add_le_add_left he' _)

/-- On uniform bipartite points the path test and the exact tour bound are equivalent. -/
theorem uniform_iff_paths {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ} (hd : 0 < d) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ)) →
      ∀ z : V → Bool, (∀ i j, z i = z j → x i j = 0) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    PathTest ρ d := by
  constructor
  · intro H q hq
    refine ⟨q,le_rfl,dvd_refl _,?_⟩
    intro V _ _ hcard x hx hu z hz f fs fd _ ft fb
    have hn : 3 ≤ Fintype.card V := by
      rw [hcard]
      nlinarith
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let r := Classical.arbitrary V
    obtain ⟨l,hl,he⟩ := H V hn r x hx hu z hz (fun i j => (f i j : ℝ))
      (fun i j => by dsimp only; rw [fs]) (fun i => by simp [fd]) (fun i j => by positivity)
      (fun i j k => by dsimp only; exact_mod_cast ft i j k)
    have hb (i j) : (f i j : ℝ) ≤ q + 1 := by exact_mod_cast fb i j
    obtain ⟨P,hP,hcost⟩ := pieces_of_tour hcard (fun i j => Nat.cast_nonneg _)
      (by positivity) hb hl
    exact ⟨P,hP,hcost.trans (he.trans (le_add_of_nonneg_right (by positivity)))⟩
  exact fun H => (uniform_iff_sparse hρ hd).mpr (sparse_of_paths H)

#print axioms sparse_of_paths
#print axioms uniform_iff_paths

/-- Test p open paths instead of a tour, also at denominator two. -/
theorem fixed_iff_paths {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ} (hd : 0 < d) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (d : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    PathTest ρ d :=
  (Join.fixed_denominator_iff ρ d hd).trans (uniform_iff_paths hρ hd)

/-- Unrestricted real points reduce to disjoint paths on square orders. -/
theorem metric_iff_paths {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℕ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    ∀ d : ℕ, b < d → PathTest ρ d := by
  rw [Join.metric_iff_uniform_bipartite ρ b]
  exact forall_congr' fun d => forall_congr' fun hd => uniform_iff_paths hρ (by omega)

#print axioms fixed_iff_paths
#print axioms metric_iff_paths

end
end RailBridge.Layers
