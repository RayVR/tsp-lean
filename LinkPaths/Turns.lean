import SixBlocks.Differences
import SixBlocks.Repaired

/-!
# Two classes at each new city

Use three orders, with two copies of each order. In each order one
class supplies the parity correction. The other two have opposite
bits. Only a city on the variable class can miss a bit.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V W A : Type} [DecidableEq V] [DecidableEq W] [Fintype A]
    {h : A → (V ⊕ W) × (V ⊕ W)} {z : A → Fin 3} {m : W → Fin 3} {p : Fin 6 → A → Bool}

def slot : Fin 6 ≃ Fin 3 × Bool := Fintype.equivOfCardEq (by decide)

def incidentClass (h : A → (V ⊕ W) × (V ⊕ W)) (z : A → Fin 3) (w : W) (i : Fin 3) :=
  (star h (.inr w)).filter fun e => z e = i

/-- Each new city uses two edges from each of two classes.
Adjacent new cities omit different classes. -/
structure Turns (h : A → (V ⊕ W) × (V ⊕ W)) (z : A → Fin 3) (m : W → Fin 3) : Prop where
  degree : ∀ w i, (incidentClass h z w i).card = if i = m w then 0 else 2
  changes : ∀ v w a, a ∈ star h (.inr v) → a ∈ star h (.inr w) → m v = m w → v = w

def Misses (h : A → (V ⊕ W) × (V ⊕ W)) (p : Fin 6 → A → Bool) (w : W)
    (j : Fin 6 × Bool) : Prop :=
  ∀ a ∈ star h (.inr w), p j.1 a ≠ j.2

variable {w : W} {j : Fin 6 × Bool} {a : A} {i : Fin 3}

theorem Turns.present (M : Turns h z m) (ha : a ∈ star h (.inr w)) : z a ≠ m w := by
  have hh : 0 < (incidentClass h z w (z a)).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  rw [M.degree] at hh
  split at hh <;> simp_all

theorem Turns.find (M : Turns h z m) (hi : i ≠ m w) :
    ∃ a ∈ star h (.inr w), z a = i := by
  have hh : 0 < (incidentClass h z w i).card := by rw [M.degree,if_neg hi]; decide
  obtain ⟨a,h⟩ := card_pos.mp hh
  exact ⟨a,mem_filter.mp h⟩

theorem Turns.four (M : Turns h z m) (w : W) : (star h (.inr w)).card = 4 := by
  rw [card_eq_sum_card_fiberwise (f := z) (t := univ) (fun _ _ => mem_univ _)]
  change (∑ i, (incidentClass h z w i).card) = 4
  simp_rw [M.degree]
  generalize m w = k
  fin_cases k <;> decide +kernel

/-- A missed city has the variable class. The target bit is the bit
that the absent class would have supplied. -/
theorem Turns.absent (M : Turns h z m)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j a = decide (z a = (slot j).1 + 1)) (hm : Misses h p w j) :
    (slot j.1).1 ≠ m w ∧ decide (m w = (slot j.1).1 + 1) = j.2 := by
  have hh (i : Fin 3) (hi : i ≠ m w) (hf : i ≠ (slot j.1).1) :
      decide (i = (slot j.1).1 + 1) ≠ j.2 := by
    obtain ⟨e,he,he'⟩ := M.find hi
    simpa only [fixed w e he j.1 (by rwa [he']),he'] using hm e he
  exact (by decide +kernel : ∀ r s : Fin 3, ∀ b : Bool,
    (∀ i, i ≠ s → i ≠ r → decide (i = r + 1) ≠ b) →
      r ≠ s ∧ decide (s = r + 1) = b) _ _ _ hh

#print axioms Turns.four
#print axioms Turns.absent

end
end RailBridge.SixBlock
