import FractionalCuts
import Mathlib.Data.ZMod.Defs

/-!
# Two rings with one rung at each column

The parameter `a` is the weight of each rung. A horizontal edge has weight `1 - a / 2`.
-/

namespace PrismBarrier

abbrev City (n : ℕ) := Fin n × Bool

variable {n : ℕ} [NeZero n]

def adj (v w : City n) : Prop :=
  (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
  (v.2 = w.2 ∧ (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1))

noncomputable def x (n : ℕ) [NeZero n] (a : ℝ) (v w : City n) : ℝ :=
  if v.1 = w.1 ∧ v.2 ≠ w.2 then a else
  if v.2 = w.2 ∧ (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) then 1 - a / 2 else 0

theorem x_zero (a : ℝ) (v w : City n) (h : ¬adj v w) : x n a v w = 0 := by
  unfold adj at h
  unfold x
  rw [if_neg (fun hv => h (.inl hv)), if_neg (fun hv => h (.inr hv))]

theorem add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i := by
  intro h
  have h10 : (1 : Fin n) = 0 := by
    have h' : i + 1 = i + 0 := by simpa using h
    exact add_left_cancel h'
  have hval := congrArg Fin.val h10
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

theorem sub_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i := by
  intro h
  have h' : i = i + 1 := by
    calc
      i = (i - 1) + 1 := (sub_add_cancel i 1).symm
      _ = i + 1 := by rw [h]
  exact add_one_ne_self hn i h'.symm

theorem add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h20 : (1 : Fin n) + 1 = 0 := by
    have h2 : i + ((1 : Fin n) + 1) = i + 0 := by
      calc
        i + ((1 : Fin n) + 1) = (i + 1) + 1 := (add_assoc i 1 1).symm
        _ = (i - 1) + 1 := by rw [h]
        _ = i := sub_add_cancel i 1
        _ = i + 0 := (add_zero i).symm
    exact add_left_cancel h2
  have hval := congrArg Fin.val h20
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Show that the prism adjacency relation is symmetric. -/
theorem adj_symm {n : ℕ} [NeZero n] {v w : City n} (h : adj v w) : adj w v := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, Or.inr h1⟩
  · exact Or.inr ⟨h2.symm, Or.inl h1⟩

/-- The prism point `x n a` is symmetric. -/
theorem x_symm (a : ℝ) (v w : City n) : x n a v w = x n a w v := by
  unfold x
  by_cases h1 : v.1 = w.1 ∧ v.2 ≠ w.2
  · have h1' : w.1 = v.1 ∧ w.2 ≠ v.2 := ⟨h1.1.symm, h1.2.symm⟩
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ (w.1 = v.1 ∧ w.2 ≠ v.2) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    rw [if_neg h1, if_neg h1']
    by_cases h2 : v.2 = w.2 ∧ (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1)
    · have h2' : w.2 = v.2 ∧ (w.1 + 1 = v.1 ∨ v.1 + 1 = w.1) := ⟨h2.1.symm, h2.2.symm⟩
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (w.2 = v.2 ∧ (w.1 + 1 = v.1 ∨ v.1 + 1 = w.1)) :=
        fun h => h2 ⟨h.1.symm, h.2.symm⟩
      rw [if_neg h2, if_neg h2']

end PrismBarrier
