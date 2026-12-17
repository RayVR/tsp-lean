import VariableOrder

/-!
# Bounds on the vertex keys

Different vertices have different integer keys.
Each key is less than `67 * Fintype.card (Block n)`.
A cell with no clause has no vertex at its clause position.
-/

namespace XorTour
open XorExpansion Node

variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)

private theorem rank_eq {d : Block n → Bool} {v w : Block n} {i j : ℕ}
    (h : rank v (d v) i = rank w (d w) j) (hi : i ≤ 66) (hj : j ≤ 66) :
    v = w ∧ i = j := by
  have hblk : blockNo v = blockNo w := by
    unfold rank at h
    split at h <;> split at h <;> omega
  have hvw : v = w := blockNo_injective hblk
  subst hvw
  refine ⟨rfl, ?_⟩
  cases hdv : d v <;> simp only [rank, hdv, Bool.false_eq_true, ↓reduceIte] at h <;> omega

private theorem raw_inj {p : Clause n → Cell n} (hp : Function.Injective p) :
    Function.Injective (raw p) := by
  intro u v h
  have h1 : (raw p u).1 = (raw p v).1 := congrArg Prod.fst h
  have h2 : (raw p u).2 = (raw p v).2 := congrArg Prod.snd h
  cases u <;> cases v <;> simp only [raw] at h1 h2
  all_goals try (split at h2 <;> omega)
  all_goals try omega
  · subst h1
    congr 1
    split at h2 <;> split at h2 <;> simp_all
  · subst h1
    exact congrArg (guardNode _) (Fin.ext (by omega))
  · exact congrArg left (Prod.ext h1 (Fin.ext (by omega)))
  · exact congrArg right (Prod.ext h1 (Fin.ext (by omega)))
  · exact congrArg clause (hp (Prod.ext h1 (Fin.ext (by omega))))

/-- Two vertices with the same key are equal. -/
theorem key_inj : Function.Injective (key P b x) := by
  intro u v h
  have hraw := rank_eq h (raw_le (place P b x) u) (raw_le (place P b x) v)
  exact raw_inj (place_inj P b x) (Prod.ext hraw.1 hraw.2)

/-- Each key is less than `67 * Fintype.card (Block n)`. -/
theorem key_lt (u : Node n) : key P b x u < 67 * Fintype.card (Block n) := by
  have hblk := blockNo_lt (raw (place P b x) u).1
  have hraw := raw_le (place P b x) u
  simp only [key, rank]
  split <;> omega

/-- A cell with no clause has no vertex at its clause position. -/
theorem missing_key (w : Cell n) (h : ¬∃ q, place P b x q = w) (u : Node n) :
    key P b x u ≠ rank w.1 (direction P x w.1) (4 * w.2.val + 3) := by
  intro heq
  have hraw := rank_eq heq (raw_le (place P b x) u) (by omega)
  cases u with
  | terminal _ _ =>
    simp only [raw] at hraw
    split at hraw <;> omega
  | guardNode _ _ | left _ | right _ =>
    simp only [raw] at hraw
    omega
  | clause q =>
    simp only [raw] at hraw
    exact h ⟨q, Prod.ext hraw.1 (Fin.ext (by omega))⟩

#print axioms key_inj
#print axioms key_lt
#print axioms missing_key

end XorTour
