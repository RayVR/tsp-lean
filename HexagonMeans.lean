import Hexagon

/-!
# Local edge counts

The eight choices of the three slot bits give an exact unit count and an upper bound on each heavy count.
-/

namespace Hexagon

open Finset

private def mkChoice (a b c : Bool) : Slot → Bool
  | 0 => a
  | 1 => b
  | 2 => c

private def choiceEquiv : Bool × Bool × Bool ≃ (Slot → Bool) where
  toFun x := mkChoice x.1 x.2.1 x.2.2
  invFun r := (r 0, r 1, r 2)
  left_inv _ := rfl
  right_inv r := by
    funext i
    fin_cases i <;> rfl

private lemma sum_choices (f : (Slot → Bool) → ℕ) :
    (∑ r : Slot → Bool, f r) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f (mkChoice a b c) := by
  rw [← Fintype.sum_equiv choiceEquiv (fun x => f (choiceEquiv x)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, choiceEquiv, Equiv.coe_fn_mk]

/-- The sum of `unitCount` for all 8 selections is equal to 8, 16, or 10. -/
theorem unit_sum (p q : Option Slot) (i : Slot) :
    (∑ r : Slot → Bool, unitCount p q r i) =
      if p = none then (if q = none then 8 else 16) else 10 := by
  rw [sum_choices]
  cases p with
  | none =>
    by_cases hq : q = none <;>
      simp [hq, unitCount, Fintype.sum_bool]
  | some s =>
    simp only [Option.some_ne_none, ↓reduceIte]
    fin_cases s <;> fin_cases i <;>
      simp [unitCount, mkChoice, Fintype.sum_bool]

private lemma heavy_aux_sum (p q : Option Slot) (b : Bool) (i : Slot)
    (hpq : p ≠ none → q = none) (hqb : q = some i → b = false) :
    (∑ r : Slot → Bool, let a := baseCount p q r i; if b then toggle a else a) ≤
      (if p = none then (if b then 0 else 8) else 6) +
      (if q = none then 0 else 8) - (if q = some i then 16 else 0) := by
  rw [sum_choices]
  cases p with
  | none =>
    by_cases hq : q = none
    · cases b <;> simp [hq, baseCount, toggle, Fintype.sum_bool]
    · by_cases hqi : q = some i
      · have hb : b = false := hqb hqi
        simp [hq, hqi, hb, baseCount, Fintype.sum_bool]
      · cases b <;> simp [hq, hqi, baseCount, toggle, Fintype.sum_bool]
  | some s =>
    have hq : q = none := hpq (Option.some_ne_none s)
    subst hq
    simp only [Option.some_ne_none, reduceCtorEq, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
    fin_cases s <;> fin_cases i <;> cases b <;>
      simp [baseCount, toggle, mkChoice, Fintype.sum_bool]

/-- The sum of `heavyCount` for all 8 selections is not more than the local limit. -/
theorem heavy_sum (d : Slot → ℕ) (q : Option Slot) (hq : Legal d q) (i : Slot) :
    (∑ r : Slot → Bool, heavyCount d q r i) ≤
      (if pair d = none then (if d i = 2 then 0 else 8) else 6) +
      (if q = none then 0 else 8) - (if q = some i then 16 else 0) := by
  have hpq : pair d ≠ none → q = none := by
    intro hp
    cases hq' : q with
    | none => rfl
    | some j => exact False.elim (hp (hq j hq').1)
  have hqb : q = some i → decide (d i = 2) = false := by
    intro hqi
    have hdi : d i = 0 := (hq i hqi).2
    simp [hdi]
  have h := heavy_aux_sum (pair d) q (decide (d i = 2)) i hpq hqb
  simpa only [heavyCount, decide_eq_true_eq] using h

end Hexagon
