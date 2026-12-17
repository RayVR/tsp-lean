import RegularPaths

/-!
# Column bounds on regular paths

The column cost `along S i` is zero or more.
If `along S i` is less than one, all positions of the column are on one side of `S`.
If `along S i` is less than two and the two ends are on one side of `S`, all positions are on that side.
-/

namespace RegularPaths
open Finset FractionalCuts CutObjectives

variable {k p : ℕ}

private def step (a b : Bool) : ℝ :=
  if a ≠ b then 1 else 0

private lemma step_nonneg (a b : Bool) : 0 ≤ step a b := by
  unfold step
  split <;> norm_num

private lemma step_triangle (a b c : Bool) : step a c ≤ step a b + step b c := by
  unfold step
  cases a <;> cases b <;> cases c <;> norm_num

private lemma step_ends_le_sum :
    ∀ {m : ℕ} (f : Fin (m + 1) → Bool) (a : Fin (m + 1)),
      step (f 0) (f a) + step (f a) (f (Fin.last m)) ≤
        ∑ j : Fin m, step (f j.castSucc) (f j.succ)
  | 0, f, a => by
    have ha : a = 0 := Fin.eq_zero a
    subst ha
    simp [step]
  | m + 1, f, a => by
    let g : Fin (m + 1) → Bool := fun x => f x.castSucc
    have hsum :
        (∑ j : Fin (m + 1), step (f j.castSucc) (f j.succ)) =
          (∑ j : Fin m, step (g j.castSucc) (g j.succ)) +
            step (g (Fin.last m)) (f (Fin.last (m + 1))) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum]
    refine Fin.lastCases ?_ ?_ a
    · have ih := step_ends_le_sum g (Fin.last m)
      have htri := step_triangle (f 0) (g (Fin.last m)) (f (Fin.last (m + 1)))
      have h0 : g 0 = f 0 := rfl
      have hs : step (f (Fin.last (m + 1))) (f (Fin.last (m + 1))) = 0 := by simp [step]
      have hsg : step (g (Fin.last m)) (g (Fin.last m)) = 0 := by simp [step]
      rw [h0, hsg, add_zero] at ih
      rw [hs, add_zero]
      linarith
    · intro b
      have ih := step_ends_le_sum g b
      have htri := step_triangle (g b) (g (Fin.last m)) (f (Fin.last (m + 1)))
      have h0 : g 0 = f 0 := rfl
      rw [h0] at ih
      change step (f 0) (g b) + step (g b) (f (Fin.last (m + 1))) ≤ _
      linarith

/-- The column cost `along S i` is zero or more. -/
theorem along_nonneg (S : Finset (City k p)) (i : Fin k) : 0 ≤ along S i :=
  Finset.sum_nonneg fun j _ => delta_nonneg S (i, j.castSucc) (i, j.succ)

/-- If `along S i` is less than one, all positions of the column are on one side of `S`. -/
theorem along_small (S : Finset (City k p)) (i : Fin k) (ht : along S i < 1) :
    ∀ a b : Fin (p + 1), (i, a) ∈ S ↔ (i, b) ∈ S := by
  let f : Fin (p + 1) → Bool := fun x => decide ((i, x) ∈ S)
  have hall : ∀ a : Fin (p + 1), f 0 = f a := by
    intro a
    have hle : step (f 0) (f a) + step (f a) (f (Fin.last p)) ≤ along S i :=
      step_ends_le_sum f a
    have hnn := step_nonneg (f a) (f (Fin.last p))
    by_contra hne
    have h1 : step (f 0) (f a) = 1 := by simp [step, hne]
    linarith
  intro a b
  have hab : decide ((i, a) ∈ S) = decide ((i, b) ∈ S) := by
    change f a = f b
    rw [← hall a, ← hall b]
  simpa using congrArg (· = true) hab

/-- If `along S i` is less than two and the two ends are on one side of `S`, all positions are on that side. -/
theorem along_middle (S : Finset (City k p)) (i : Fin k) (ht : along S i < 2)
    (hs : (i, 0) ∈ S ↔ (i, Fin.last p) ∈ S) :
    ∀ a b : Fin (p + 1), (i, a) ∈ S ↔ (i, b) ∈ S := by
  let f : Fin (p + 1) → Bool := fun x => decide ((i, x) ∈ S)
  have hend : f 0 = f (Fin.last p) := by
    simp [f, hs]
  have hall : ∀ a : Fin (p + 1), f 0 = f a := by
    intro a
    have hle : step (f 0) (f a) + step (f a) (f (Fin.last p)) ≤ along S i :=
      step_ends_le_sum f a
    by_contra hne
    have h1 : step (f 0) (f a) = 1 := by simp [step, hne]
    have h2 : step (f a) (f (Fin.last p)) = 1 := by
      rw [← hend]
      simp [step, Ne.symm hne]
    linarith
  intro a b
  have hab : decide ((i, a) ∈ S) = decide ((i, b) ∈ S) := by
    change f a = f b
    rw [← hall a, ← hall b]
  simpa using congrArg (· = true) hab

#print axioms along_nonneg
#print axioms along_small
#print axioms along_middle

end RegularPaths
