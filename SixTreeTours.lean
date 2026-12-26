import TripleTurns
import ShoreTour

/-!
# Three fixed metric tours with a specified saving

Omit a chosen root edge in all three walks. Shortcut each of the
three walks once. The same three tours work for every symmetric metric.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts TSPRealTours
noncomputable section

variable {V E U : Type} [Fintype E] [Fintype U] [DecidableEq U] [Nontrivial U]
    {g : E → V × V} {a : Fin 4 → V}

/-- The three tours use no more than twice the total cost of all
edge copies other than the specified root edge. -/
theorem TripleRows.three_tours (h : TripleRows g a 1 0) (d : Fin 4) (b : Option V → U)
    (hb : Function.Surjective b) (r : U) :
    ∃ l : Fin 3 → List U, (∀ i, IsTour r (l i)) ∧
    ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) + 2 * c (b (some (a d))) (b none) ≤
        4 * objective c (graphPoint 4 (fun e =>
          (b (close g a e).1,b (close g a e).2))) := by
  obtain ⟨W,hc,he,_,_,hg,ha⟩ := h.omit_edge d
  choose l ht hl using fun i => copies_tour (close g a) (W i) (hc i) (he i) b hb r
  refine ⟨l,ht,?_⟩
  intro c hs hz htri
  let w := fun e => c (b (close g a e).1) (b (close g a e).2)
  have hsum : (∑ i, price w (W i)) = ∑ e, w e * (∑ i, W i e : ℕ) := by
    unfold price
    rw [sum_comm]
    simp only [Nat.cast_sum,mul_sum]
  have hroot : (∑ j, w (.inr j) * (↑(∑ i, W i (.inr j) : ℕ) : ℝ)) =
      (∑ j, w (.inr j) * 2) - w (.inr d) * 2 := by
    calc
      _ = ∑ j, (w (.inr j) * 2 - if j = d then w (.inr d) * 2 else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j = d <;> simp [ha,h]
      _ = _ := by rw [sum_sub_distrib]; simp
  refine (add_le_add (sum_le_sum (fun i _ => hl i c hs hz htri)) le_rfl).trans_eq ?_
  rw [hsum,graphPoint_cost _ _ _ hs]
  change _ = 4 * ((2 / (↑(4 : ℕ) : ℝ)) * ∑ e, w e)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type w,hroot]
  change _ + 2 * w (.inr d) = _
  simp only [hg,Nat.cast_ofNat,← sum_mul]
  ring

#print axioms TripleRows.three_tours

end
end CutParityLaw.Six
