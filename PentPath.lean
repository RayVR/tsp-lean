import PentTree

/-!
# A walk along four sides of the pentagon

A doubled edge at an outer triangle determines which side to omit.
The two internal unit edges give the counts for the other two sides.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {V : Type} {p : Fin 5 → V} {D : V ⊕ Fin 4 → Bool}

/-- These conditions use only the three new triangles and the two unit edges. -/
structure Local (p : Fin 5 → V) (D : V ⊕ Fin 4 → Bool) : Prop where
  left : bit (D (.inl (p 0))) + bit (D (.inl (p 1))) + bit (D (.inr 0)) = 1
  mid : bit (D (.inr 1)) + bit (D (.inl (p 2))) + bit (D (.inr 2)) = 1
  right : bit (D (.inr 3)) + bit (D (.inl (p 3))) + bit (D (.inl (p 4))) = 1
  fst : D (.inr 0) = D (.inr 1)
  snd : D (.inr 2) = D (.inr 3)

/-- The path does not use the edge from position four to position zero. -/
def path [DecidableEq V] (p : Fin 5 → V) (D : V ⊕ Fin 4 → Bool) (u w : V) : ℕ :=
  bit (!D (.inl (p 0))) * edgeUse (p 0) (p 1) u w +
  bit (!D (.inr 0)) * edgeUse (p 1) (p 2) u w +
  bit (!D (.inr 3)) * edgeUse (p 2) (p 3) u w +
  bit (!D (.inl (p 4))) * edgeUse (p 3) (p 4) u w

/-- Extend colors to the two new unit edges. -/
def extend (p : Fin 5 → V) (f : V → Bool) : V ⊕ Fin 4 → Bool
  | .inl u => f u
  | .inr i => if i.val < 2 then f (p 1) else f (p 3)

variable [DecidableEq V]

theorem Local.cost_bound (h : Local p D) (f : V → Bool)
    (hf : ∀ u w, 0 < path p D u w → f u = f w) :
    cost (f ∘ p) ≤ 3 := by
  have h01 : side (f (p 0)) (f (p 1)) ≤ bit (D (.inl (p 0))) := by
    cases hd : D (.inl (p 0))
    · simp [side, hf (p 0) (p 1) (by simp [path, hd, bit, edgeUse])]
    · simp only [side, bit, ↓reduceIte]; split_ifs <;> omega
  have h12 : side (f (p 1)) (f (p 2)) ≤ bit (D (.inr 0)) := by
    cases hd : D (.inr 0)
    · simp [side, hf (p 1) (p 2) (by simp [path, hd, bit, edgeUse])]
    · simp only [side, bit, ↓reduceIte]; split_ifs <;> omega
  have h23 : side (f (p 2)) (f (p 3)) ≤ bit (D (.inr 3)) := by
    cases hd : D (.inr 3)
    · simp [side, hf (p 2) (p 3) (by simp [path, hd, bit, edgeUse])]
    · simp only [side, bit, ↓reduceIte]; split_ifs <;> omega
  have h34 : side (f (p 3)) (f (p 4)) ≤ bit (D (.inl (p 4))) := by
    cases hd : D (.inl (p 4))
    · simp [side, hf (p 3) (p 4) (by simp [path, hd, bit, edgeUse])]
    · simp only [side, bit, ↓reduceIte]; split_ifs <;> omega
  have h40 : side (f (p 4)) (f (p 0)) ≤ 1 := by
    simp only [side]; split_ifs <;> omega
  have hl := h.left
  have hr := h.right
  simp [cost, Fin.sum_univ_five]
  omega

theorem Local.branch_colors (h : Local p D) (f : V → Bool)
    (hf : ∀ u w, 0 < path p D u w → f u = f w) (i j k : Fin 3)
    (hj : D (branch p i j) = false) (hk : D (branch p i k) = false) :
    extend p f (branch p i j) = extend p f (branch p i k) := by
  have hcol : ∀ m : Fin 3, D (branch p i m) = false →
      extend p f (branch p i m) = ![f (p 1), f (p 2), f (p 3)] i := by
    intro m hm
    fin_cases i <;> fin_cases m <;>
      simp [branch, extend, show (3 : Fin 4).val = 3 from rfl] at hm ⊢
    · exact hf (p 0) (p 1) (by simp [path, hm, bit, edgeUse])
    · exact hf (p 1) (p 2) (by simp [path, h.fst, hm, bit, edgeUse])
    · exact (hf (p 2) (p 3) (by simp [path, ← h.snd, hm, bit, edgeUse])).symm
    · exact (hf (p 3) (p 4) (by simp [path, hm, bit, edgeUse])).symm
  exact (hcol j hj).trans (hcol k hk).symm

#print axioms Local.cost_bound
#print axioms Local.branch_colors

variable {I T : Type} [Fintype V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ} {a : I → Bool}
    {M : I → Bool}

theorem local_of_state [Fintype T] (hy : Mixed (squares v) (triangles t p) (expand p x))
    (st : State (squares v) (expand p x) a D M) : Local p D := by
  have h (i : Fin 3) := st.tri hy (.inr i)
  simp only [Fin.sum_univ_three, triangles] at h
  refine ⟨?_,?_,?_,st.unit _ _ ?_,st.unit _ _ ?_⟩
  · simpa [branch, add_assoc] using h 0
  · simpa [branch, add_assoc] using h 1
  · simpa [branch, add_assoc] using h 2
  · change (1 : ℝ) ≤ ((2 : ℕ) : ℝ) / 2
    norm_num
  · change (1 : ℝ) ≤ ((2 : ℕ) : ℝ) / 2
    norm_num

variable [Fintype I] [DecidableEq I] [Fintype T]

/-- Keep the unit edges, squares and triangles on the initial cities. Then add the new path. -/
noncomputable def walk (L : Selection (squares v) (expand p x) a)
    (t : T × Fin 3 → V) (D : V ⊕ Fin 4 → Bool) (M : I → Bool) (z : Bool) (u w : V) : ℕ :=
  L.walk D M z (.inl u) (.inl w) + triWalk t (D ∘ Sum.inl) u w + path p D u w

#print axioms local_of_state

end SquareAxes.Pent
