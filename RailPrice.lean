import RailCharge

/-!
# A price for every edge between the rails

A pair on one rail requires two edges between the rails.
A pair on different rails requires one. Four contacts require two
if the exterior has the rail partition.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {I : Type} [Fintype I] {p : I → ℝ} {t : I → Fin 7} {q : Fin 7 → ℝ}

def price (j : Fin 7) (z : Bool) : ℝ :=
  (if j = 6 then 0 else if j = 0 ∨ j = 1 then 2 else 1) + (if j = 6 ∧ z then 2 else 0)

theorem price_sum (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (ht : ∑ i, p i = 1) (h₀ : q 0 = q 1) (h₆ : q 6 = 1/3) (bad : I → Bool) :
    (∑ i, p i * price (t i) (bad i)) =
      2/3 + 2 * (q 0 + ∑ i, if t i = 6 ∧ bad i then p i else 0) := by
  let f := fun j : Fin 7 => if j = 6 then 0 else if j = 0 ∨ j = 1 then (2 : ℝ) else 1
  have hid (i : I) : p i * price (t i) (bad i) =
      p i * f (t i) + 2 * (if t i = 6 ∧ bad i then p i else 0) := by
    unfold price f
    rw [mul_add]
    split_ifs <;> ring
  have hq : (∑ j, q j * f j) = 2/3 + 2 * q 0 := by
    have hs : ∑ j, q j = 1 := by
      simpa [ht] using (pattern_sum hp (fun _ => 1)).symm
    have ht' : ∀ j : Fin 7, f j = ![(2 : ℝ), 2, 1, 1, 1, 1, 0] j := by
      intro j
      fin_cases j <;> simp +decide [f]
    simp_rw [ht']
    norm_num [Fin.sum_univ_succ] at hs ⊢
    linarith!
  simp_rw [hid, sum_add_distrib, pattern_sum hp f, hq, ← mul_sum]
  ring

def cutCost {W : Bool → Type} (v w : Σ r, W r) : ℝ := jump v.1 w.1

theorem price_le {W : Bool → Type} {X E F : Type} [Fintype E] [Fintype F]
    {a : ∀ r, Bool → W r} {j : Fin 7}
    {e : E → (Σ r, W r) × (Σ r, W r)} {d : F → X × X} {b : Fin (arity j) → X}
    (ha : Attached e (contacts a j)) (hd : Attached d b)
    (hc : Connected (edges e (contacts a j) d b) univ)
    (z : Bool) (hz : z = true → Obstructs d b (split j)) :
    price j z ≤ ∑ x, cutCost (e x).1 (e x).2 := by
  have h := crossing_charge a ha hd hc z hz
  unfold price cutCost
  unfold boundary at h
  exact_mod_cast h

#print axioms price_le
#print axioms price_sum

end
end RailBridge.Join.TwoRails
