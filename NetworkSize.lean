import DirectedNetwork

/-!
This module gives lower and upper limits for the number of vertices in the network.
-/

namespace DirectedGap

private lemma card_inside_zero (r : ℕ) : Fintype.card (Inside r 0) = r := by
  change Fintype.card (Fin r) = r
  exact Fintype.card_fin r

private lemma card_vertex_eq (r k : ℕ) :
    Fintype.card (Vertex r k) = r * (2 + Fintype.card (Inside r k)) := by
  simp [Vertex, Children, Ends]

private lemma card_vertex_zero (r : ℕ) :
    Fintype.card (Vertex r 0) = r * (2 + r) := by
  rw [card_vertex_eq, card_inside_zero]

private lemma card_vertex_succ (r k : ℕ) :
    Fintype.card (Vertex r (k + 1)) = r * (2 + Fintype.card (Vertex r k)) := by
  rw [card_vertex_eq]
  rfl

private lemma vertex_bounds_strong {r : ℕ} (hr : 6 ≤ r) (k : ℕ) :
    r ^ (k + 2) ≤ Fintype.card (Vertex r k) ∧
      Fintype.card (Vertex r k) + 3 ≤ 2 * r ^ (k + 2) := by
  induction k with
  | zero =>
    rw [card_vertex_zero]
    simp only [zero_add, pow_two]
    constructor <;> nlinarith
  | succ k ih =>
    rw [card_vertex_succ]
    rcases ih with ⟨hlo, hhi⟩
    constructor
    · calc
        r ^ (k + 1 + 2) = r * r ^ (k + 2) := by ring
        _ ≤ r * (2 + Fintype.card (Vertex r k)) :=
          Nat.mul_le_mul_left r (le_trans hlo (Nat.le_add_left _ 2))
    · calc
        r * (2 + Fintype.card (Vertex r k)) + 3
            ≤ r * (2 + Fintype.card (Vertex r k)) + r := by omega
        _ = r * (Fintype.card (Vertex r k) + 3) := by ring
        _ ≤ r * (2 * r ^ (k + 2)) := Nat.mul_le_mul_left r hhi
        _ = 2 * r ^ (k + 1 + 2) := by ring

/-- The number of vertices in `Vertex r k` is between `r ^ (k + 2)` and `2 * r ^ (k + 2)`. -/
theorem vertex_bounds {r : ℕ} (hr : 6 ≤ r) (k : ℕ) :
    r ^ (k + 2) ≤ Fintype.card (Vertex r k) ∧ Fintype.card (Vertex r k) ≤ 2 * r ^ (k + 2) := by
  rcases vertex_bounds_strong hr k with ⟨hlo, hhi⟩
  exact ⟨hlo, by omega⟩

/-- A lower limit on `Fintype.card (Vertex r k)` gives a lower limit on `r`. -/
theorem order_from_size {r : ℕ} (hr : 6 ≤ r) (k K d : ℕ)
    (h : 2 * K ^ (k + 2) * (d + 1) ^ (6 * (k + 2)) ≤ Fintype.card (Vertex r k)) :
    K * (d + 1) ^ 6 ≤ r := by
  have hpow : (K * (d + 1) ^ 6) ^ (k + 2) ≤ r ^ (k + 2) := by
    have hmul : 2 * (K * (d + 1) ^ 6) ^ (k + 2) ≤ 2 * r ^ (k + 2) := by
      calc
        2 * (K * (d + 1) ^ 6) ^ (k + 2)
            = 2 * K ^ (k + 2) * (d + 1) ^ (6 * (k + 2)) := by
              rw [mul_pow, ← pow_mul, mul_assoc]
        _ ≤ Fintype.card (Vertex r k) := h
        _ ≤ 2 * r ^ (k + 2) := (vertex_bounds hr k).2
    omega
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero (k + 1))).mp hpow

#print axioms vertex_bounds
#print axioms order_from_size

end DirectedGap
