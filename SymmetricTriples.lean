import BalancedTurns
import ShortcutMix

/-!
# Cyclic averages of oriented turns

Each center can use a different amount of the same edge.
The mean of the three choices of center preserves the internal mass.
-/

namespace FractionalCuts
open Finset
noncomputable section

/-- Calculate the mean of a turn weight for its three possible centers. -/
def symmetrizeTurns {V : Type} (T : V → V → V → ℝ) (v a b : V) : ℝ :=
  (T v a b + T a v b + T b a v) / 3

variable {V : Type} [Fintype V] {T : V → V → V → ℝ}

/-- The two arm weights and the shortcut weight give the edge weight. -/
theorem used_symmetrizeTurns (hs : ∀ i j k, T i j k = T i k j) (i j : V) :
    used (symmetrizeTurns T) i j = (used T i j + used T j i + joined T i j) / 3 := by
  have hj : (∑ k, T k j i) = ∑ k, T k i j := sum_congr rfl fun k _ => hs k j i
  simp only [used, symmetrizeTurns, joined, ← sum_div, sum_add_distrib, hj]

omit [Fintype V] in
/-- All three choices of center give the same total on a set. -/
theorem tripleMass_symmetrizeTurns (T : V → V → V → ℝ) (S : Finset V) :
    tripleMass (symmetrizeTurns T) S = tripleMass T S := by
  have hswap : (∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T a v b) = tripleMass T S := sum_comm
  have hcycle : (∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T b a v) = tripleMass T S := by
    calc
      _ = ∑ v ∈ S, ∑ b ∈ S, ∑ a ∈ S, T b a v :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ b ∈ S, ∑ v ∈ S, ∑ a ∈ S, T b a v := sum_comm
      _ = tripleMass T S := sum_congr rfl fun _ _ => sum_comm
  simp only [tripleMass,symmetrizeTurns, ← sum_div,sum_add_distrib]
  rw [hswap, hcycle]
  unfold tripleMass
  ring

#print axioms used_symmetrizeTurns
#print axioms tripleMass_symmetrizeTurns

end
end FractionalCuts
