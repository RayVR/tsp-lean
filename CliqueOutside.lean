import CliqueTrees

/-!
# Handle turns and teeth

The two uncovered arms and the turns in one tooth give an upper limit
for each handle turn. The uncovered cost and the tooth payments then give
an upper limit for the handle loss.
-/

namespace FractionalCuts
open Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The uncovered arms and the tooth turns give an upper limit for each handle turn. -/
theorem turn_le_inside (H : Finset V) (G : Finset (Finset V))
    (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) (v a b : V) :
    turn H v a b ≤
      (uncovered H G v a + uncovered H G v b) + ∑ A ∈ G, insideTurn H A v a b := by
  have hua : 0 ≤ uncovered H G v a := uncovered_nonneg H G hd v a
  have hub : 0 ≤ uncovered H G v b := uncovered_nonneg H G hd v b
  have hinside (A : Finset V) : 0 ≤ insideTurn H A v a b := by
    unfold insideTurn
    split_ifs
    · exact turn_nonneg H v a b
    · exact le_rfl
  have hsum : 0 ≤ ∑ A ∈ G, insideTurn H A v a b :=
    sum_nonneg fun A _ => hinside A
  by_cases ha : ∃ A ∈ G, v ∈ A ∧ a ∈ A
  · obtain ⟨A, hA, hvA, haA⟩ := ha
    by_cases hb : ∃ B ∈ G, v ∈ B ∧ b ∈ B
    · obtain ⟨B, hB, hvB, hbB⟩ := hb
      have hAB : A = B := by
        by_contra hne
        exact disjoint_left.mp (hd A hA B hB hne) hvA hvB
      subst hAB
      have hAt : insideTurn H A v a b = turn H v a b := by
        simp [insideTurn, hvA, haA, hbB]
      have hsingle : insideTurn H A v a b ≤ ∑ T ∈ G, insideTurn H T v a b :=
        single_le_sum (f := fun T => insideTurn H T v a b) (fun T _ => hinside T) hA
      linarith
    · have hsep : ∀ T ∈ G, v ∈ T → b ∉ T :=
        fun T hT hvT hbT => hb ⟨T, hT, hvT, hbT⟩
      have hle : turn H v a b ≤ delta H v b := by
        by_cases hvH : v ∈ H <;> by_cases haH : a ∈ H <;> by_cases hbH : b ∈ H <;>
          norm_num [turn, delta, hvH, haH, hbH]
      rw [uncovered_eq_delta H G v b hsep]
      linarith
  · have hsep : ∀ T ∈ G, v ∈ T → a ∉ T :=
      fun T hT hvT haT => ha ⟨T, hT, hvT, haT⟩
    have hle : turn H v a b ≤ delta H v a := by
      by_cases hvH : v ∈ H <;> by_cases haH : a ∈ H <;> by_cases hbH : b ∈ H <;>
        norm_num [turn, delta, hvH, haH, hbH]
    rw [uncovered_eq_delta H G v a hsep]
    linarith

/-- The uncovered cost and the tooth payments give an upper limit for the handle loss. -/
theorem loss_le_inside {x : V → V → ℝ} {T : V → V → V → ℝ} (h : FullTurns x T)
    (H : Finset V) (G : Finset (Finset V))
    (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) :
    loss T H ≤ 4 * objective (uncovered H G) x + ∑ A ∈ G, payment T (insideTurn H A) := by
  have hle : payment T (turn H) ≤
      payment T (fun v a b =>
        (uncovered H G v a + uncovered H G v b) + ∑ A ∈ G, insideTurn H A v a b) :=
    h.pay_mono fun v a b _ => turn_le_inside H G hd v a b
  rw [payment_add, h.arms, payment_sum] at hle
  exact hle

#print axioms turn_le_inside
#print axioms loss_le_inside

end FractionalCuts
