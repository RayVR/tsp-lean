import VariableGraph

/-!
# Arc neighbors of left, right, and clause nodes

Each theorem gives the possible neighbor of a left, right, or clause node along a unit arc.
-/

namespace XorTour
open XorExpansion Node

variable {n : ℕ} {P : Ports n} {b : Eqn n → Bool} {v : Block n} {j : Fin 16} {u : Node n} {q : Clause n}

theorem into_left (h : Arc P b u (left (v,j))) :
    u = guardNode v j.castSucc ∨ u = right (v,j) := by
  cases u with
  | guardNode w k =>
    rw [guard_out] at h
    rcases h with h | h
    · rcases prev_kind w k with hp | ⟨_, _, hp⟩ <;> simp [hp] at h
    · rcases post_kind w k with hq | ⟨l, rfl, hq⟩
      · simp [hq] at h
      · rw [hq] at h
        simp only [left.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .inl rfl
  | right w =>
    simp only [Arc] at h
    exact .inr (congrArg right h)
  | _ => simp [Arc] at h

theorem from_right (h : Arc P b (right (v,j)) u) :
    u = guardNode v j.succ ∨ u = left (v,j) := by
  cases u with
  | guardNode w k =>
    rw [guard_in] at h
    rcases h with h | h
    · rcases prev_kind w k with hp | ⟨l, rfl, hp⟩
      · simp [hp] at h
      · rw [hp] at h
        simp only [right.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .inl rfl
    · rcases post_kind w k with hq | ⟨_, _, hq⟩ <;> simp [hq] at h
  | left w =>
    simp only [Arc] at h
    exact .inr (congrArg left h.symm)
  | _ => simp [Arc] at h

theorem from_left (h : Arc P b (left (v,j)) u) :
    u = guardNode v j.castSucc ∨ (u = right (v,j) ∧ ¬∃ t, Attach P b (v,j) t) ∨
      ∃ t, u = clause t ∧ Attach P b (v,j) t := by
  cases u with
  | guardNode w k =>
    rw [guard_in] at h
    rcases h with h | h
    · rcases prev_kind w k with hp | ⟨_, _, hp⟩ <;> simp [hp] at h
    · rcases post_kind w k with hq | ⟨l, rfl, hq⟩
      · simp [hq] at h
      · rw [hq] at h
        simp only [left.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .inl rfl
  | right w =>
    simp only [Arc] at h
    exact .inr (.inl ⟨congrArg right h.1.symm, h.2⟩)
  | clause t =>
    simp only [Arc] at h
    exact .inr (.inr ⟨t, rfl, h⟩)
  | _ => simp [Arc] at h

theorem into_clause (h : Arc P b u (clause q)) : ∃ w, u = left w ∧ Attach P b w q := by
  cases u with
  | guardNode w k =>
    rw [guard_out] at h
    rcases h with h | h
    · rcases prev_kind w k with hp | ⟨_, _, hp⟩ <;> simp [hp] at h
    · rcases post_kind w k with hq | ⟨_, _, hq⟩ <;> simp [hq] at h
  | left w =>
    simp only [Arc] at h
    exact ⟨w, rfl, h⟩
  | _ => simp [Arc] at h

#print axioms into_left
#print axioms from_right
#print axioms from_left
#print axioms into_clause

end XorTour
