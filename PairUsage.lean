import SquareAverage
import SquareUsage

/-!
# Cost of the rails and cap edges of a chain

For an unmatched chain, a change of sign exchanges the two parallel rails.
It also exchanges the selected cross edge at each square.
Each internal row edge occurs a maximum of one time in each walk.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B) (q : B × Bool → Bool)

def chainFee (h : B × Bool → Bool) (p : V × Bool) (r A b : ℝ) : ℝ :=
  (r + if pairDouble a j t D (q ∘ j) p then r else 0) +
    ((if pairRow a j t D (q ∘ j) p then A else 0) + (if q (j p) then b else 0) +
      2 * (if pairRepair a j h p then A else 0))

private theorem signs_cost (y d q : Bool → Bool)
    (hd : d true ≠ d false) (hq : q true ≠ q false) (r A b : ℝ) (ha : 0 ≤ A) :
    (∑ s, ((r + if d s then r else 0) + ((if y s then A else 0) + if q s then b else 0))) ≤
      3 * r + 2 * A + b := by
  have hy (s : Bool) : (if y s then A else 0) ≤ A := by split <;> simp [ha]
  have h (z : Bool → Bool) (hz : z true ≠ z false) (c : ℝ) :
      (if z true then c else 0) + (if z false then c else 0) = c := by
    cases h₁ : z true <;> cases h₂ : z false <;> simp_all
  rw [Fintype.sum_bool]
  linarith only [hy true, hy false, h d hd r, h q hq b]

private theorem digon_usage (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (z : B × Bool → Bool) (h : Bool → B × Bool → Bool) (p : V × Bool) (hp : a (a p) = p)
    (r A b : ℝ) (ha : 0 ≤ A) :
    (∑ s, chainFee a j t D (crossBit D z s) (h s) p r A b) ≤
      if (j p).1 ∈ D then 2 * r + 2 * b else 3 * r + 2 * A + b := by
  by_cases hm : (j p).1 ∈ D
  · simp [chainFee, pairDouble, pairRepair, pairRow, crossBit, hp, hm, Fintype.sum_bool]
  rw [if_neg hm]
  simp only [chainFee, pairRepair, if_pos hp, Bool.false_eq_true, if_false, mul_zero, add_zero]
  refine signs_cost (fun s => pairRow a j t D (crossBit D z s ∘ j) p)
    (fun s => pairDouble a j t D (crossBit D z s ∘ j) p) (fun s => crossBit D z s (j p)) ?_ ?_ r A b ha
  · cases he : (j p).2 <;> simp [pairDouble, hp, hd p hp, hm, he, crossBit]
  · simp [crossBit, hm]

theorem chain_usage
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (u : B × Bool → Bool) (z : Bool → B × Bool → Bool)
    (p : V × Bool) (r A b : ℝ) (hn : 0 ≤ A) :
    (∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
      let q := crossBit D (z d) s
      let y := innerBit R (t ∘ i) D q
      let h := repairBit R D (fun x => u x ^^ d) y k
      chainFee a j t D q h p r A b) ≤
      squareFee (decide (a (a p) = p)) (decide ((j p).1 ∈ D)) r A b := by
  by_cases hp : a (a p) = p
  · let F := if (j p).1 ∈ D then 2 * r + 2 * b else 3 * r + 2 * A + b
    calc
      _ ≤ ∑ _ : Bool, ∑ _ : Bool, F := by
        refine sum_le_sum fun d _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun k _ => digon_usage a j t D hd (z d)
          (fun s => repairBit R D (fun x => u x ^^ d)
            (innerBit R (t ∘ i) D (crossBit D (z d) s)) k) p hp r A b hn
      _ = _ := by
        by_cases hm : (j p).1 ∈ D <;>
          simp [Fintype.sum_bool, F, squareFee, hp, hm] <;> ring
  · obtain ⟨e, rfl⟩ := show ∃ e, i e = p from ⟨_, hij p hp⟩
    have hh (f : B × Bool → Bool) : (f ∘ j) ∘ i = f := by funext z; simp [hji]
    simp only [chainFee, hh, pairDouble_end a j i t D _ hi hji,
      pairRow_end a R j i t D _ hi hji ha, pairRepair, if_neg hp, hji, sum_add_distrib]
    have hu := square_usage R (t ∘ i) D htri hD u z e A b
    simp only [sum_add_distrib] at hu
    by_cases hm : e.1 ∈ D <;>
      simp [squareFee, hp, hm, Fintype.sum_bool] at hu ⊢ <;> linarith only [hu]

#print axioms chain_usage

end
end RailBridge
