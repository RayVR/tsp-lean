import PathSystems

/-!
Each sum-of-squares witness on the unordered path system gives a signed witness at one lower level.
-/

namespace PathSystems

open Finset Localizing StandardSA StandardSOS LiteralLifting

variable {V : Type} [Fintype V] [LinearOrder V]

/-- Each `SOS` witness at level `r` gives an `SA` witness at level `r - 1` that has the same projection. -/
theorem exists_sa {r : ℕ} (hr : 1 ≤ r) {e : Edge V}
    {y : Finset (Edge V) → ℝ} (hy : SOS e r y) :
    ∃ z, SA e (r - 1) z ∧ StandardSA.projection z = StandardSA.projection y := by
  let z : Finset (Edge V) → ℝ := fun S => if S.card ≤ r then y S else 0
  have heval : ∀ (S : Finset (Edge V)) (N : List (Edge V)),
      S.card + N.length ≤ r → eval z S N = eval y S N := fun S N h =>
    eval_congr fun U hU => if_pos (hU.trans h)
  have heval_ins : ∀ (a : Edge V) (S : Finset (Edge V)) (N : List (Edge V)),
      S.card + N.length ≤ r - 1 → eval z (insert a S) N = eval y (insert a S) N := by
    intro a S N h
    apply heval
    have hcard := card_insert_le a S
    omega
  refine ⟨z, ?_, ?_⟩
  · refine {
      normalized := by simp [z, hy.normalized]
      truncated := fun S hS => by
        dsimp [z]
        rw [if_neg (by omega)]
      test_nonneg := fun S N _ _ hbudget => by
        rw [heval S N (by omega)]
        exact psd_eval_nonneg hy.psd S N (by omega)
      box_nonneg := fun S N _ _ hbudget a => by
        rw [heval_ins a S N hbudget, ← eval_insert]
        exact psd_eval_nonneg (hy.lower_box_psd a) S N hbudget
      box_le := fun S N _ _ hbudget a => by
        rw [heval_ins a S N hbudget, heval S N (by omega)]
        have hle := psd_sub_eval_le (hy.upper_box_psd a) S N hbudget
        rwa [eval_insert] at hle
      degree := fun S N _ _ hbudget i => by
        rw [heval S N (by omega)]
        calc
          (∑ a ∈ incidentEdges i, eval z (insert a S) N) =
              ∑ a ∈ incidentEdges i, eval y (insert a S) N :=
            sum_congr rfl fun a _ => heval_ins a S N hbudget
          _ = eval (fun U => ∑ a ∈ incidentEdges i, y (insert a U)) S N := by
            rw [eval_sum]
            exact sum_congr rfl fun a _ => (eval_insert y a S N).symm
          _ = eval (fun U => rhs e (incidentEdges i) * y U) S N :=
            eval_congr fun U hU => hy.degree U (by omega) i
          _ = rhs e (incidentEdges i) * eval y S N :=
            eval_const_mul (rhs e (incidentEdges i)) y S N
      subtour := fun S N _ _ hbudget f hf => by
        have hcut : ∑ a ∈ cutEdges f, eval z (insert a S) N =
            ∑ a ∈ cutEdges f, eval y (insert a S) N :=
          sum_congr rfl fun a _ => heval_ins a S N hbudget
        rw [hcut, heval S N (by omega)]
        have hres := psd_linearResidual_eval_nonneg (hy.subtour_psd f hf) S N hbudget
        simp only [one_mul] at hres
        linarith }
  · funext i j
    unfold StandardSA.projection value
    split_ifs
    · exact heval _ [] (by simp [hr])
    · exact heval _ [] (by simp [hr])
    · rfl

#print axioms exists_sa

end PathSystems
