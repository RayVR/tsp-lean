import PentCost
import MixedFourThirds

/-!
# Replace a pentagon by three triangles

The replacement adds four cities and two unit edges.
The new triangles have a common path through the two unit edges.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type}

def squares (v : I × Bool × Bool → V) : I × Bool × Bool → V ⊕ Fin 4 :=
  fun a => .inl (v a)

/-- The two outer triangles have two pentagon vertices each. -/
def branch (p : Fin 5 → V) (i j : Fin 3) : V ⊕ Fin 4 :=
  ![![Sum.inl (p 0), Sum.inl (p 1), Sum.inr 0],
    ![Sum.inr 1, Sum.inl (p 2), Sum.inr 2],
    ![Sum.inr 3, Sum.inl (p 3), Sum.inl (p 4)]] i j

def triangles (t : T × Fin 3 → V) (p : Fin 5 → V) :
    (T ⊕ Fin 3) × Fin 3 → V ⊕ Fin 4
  | (.inl i, j) => .inl (t (i,j))
  | (.inr i, j) => branch p i j

variable [DecidableEq V]

/-- The three pentagon sides that do not occur in the triangles. -/
def removed (p : Fin 5 → V) (u w : V) : ℕ :=
  edgeUse (p 1) (p 2) u w + edgeUse (p 2) (p 3) u w + edgeUse (p 4) (p 0) u w

/-- An edge of weight one half from a pentagon city to a new city. -/
def spoke (p : Fin 5 → V) (u : V) (i : Fin 4) : ℕ :=
  ![(if u = p 0 then 1 else 0) + (if u = p 1 then 1 else 0),
    (if u = p 2 then 1 else 0), (if u = p 2 then 1 else 0),
    (if u = p 3 then 1 else 0) + (if u = p 4 then 1 else 0)] i

def inner (i j : Fin 4) : ℕ :=
  2 * edgeUse 0 1 i j + edgeUse 1 2 i j + 2 * edgeUse 2 3 i j

noncomputable def expand (p : Fin 5 → V) (x : V → V → ℝ) :
    V ⊕ Fin 4 → V ⊕ Fin 4 → ℝ
  | .inl u, .inl w => x u w - removed p u w / 2
  | .inl u, .inr i => spoke p u i / 2
  | .inr i, .inl u => spoke p u i / 2
  | .inr i, .inr j => inner i j / 2

end SquareAxes.Pent

namespace SquareAxes

open Finset FractionalCuts Pent

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

open TourCertificate

private lemma sum_removed_eq_sum_spoke (p : Fin 5 → V) (u : V) :
    ∑ w, removed p u w = ∑ i, spoke p u i := by
  simp only [removed, sum_add_distrib, sum_edgeUse, Fin.sum_univ_four, spoke,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  omega

private lemma sum_spoke_add_inner (p : Fin 5 → V) (i : Fin 4) :
    ∑ w, spoke p w i + ∑ j, Pent.inner i j = 4 := by
  fin_cases i <;> simp [spoke, sum_add_distrib, Pent.inner, edgeUse, Fin.sum_univ_four]

private lemma removed_cases (h : OnePentagon v t p x) (u w : V) :
    removed p u w = 0 ∨ (removed p u w = 1 ∧ x u w = 1 / 2) := by
  by_cases h12 : u = p 1 ∧ w = p 2
  · rcases h12 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], h.pent 1⟩
  by_cases h21 : u = p 2 ∧ w = p 1
  · rcases h21 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], by rw [h.feasible.symm]; exact h.pent 1⟩
  by_cases h23 : u = p 2 ∧ w = p 3
  · rcases h23 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], h.pent 2⟩
  by_cases h32 : u = p 3 ∧ w = p 2
  · rcases h32 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], by rw [h.feasible.symm]; exact h.pent 2⟩
  by_cases h40 : u = p 4 ∧ w = p 0
  · rcases h40 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], h.pent 4⟩
  by_cases h04 : u = p 0 ∧ w = p 4
  · rcases h04 with ⟨rfl, rfl⟩
    exact Or.inr ⟨by simp [removed, edgeUse, h.inj.eq_iff], by rw [h.feasible.symm]; exact h.pent 4⟩
  exact Or.inl (by simp [removed, edgeUse, h12, h21, h23, h32, h40, h04])

theorem OnePentagon.expand_eq (h : OnePentagon v t p x) {u w : V} (hu : x u w ≠ 1 / 2) :
    expand p x (.inl u) (.inl w) = x u w := by
  rcases removed_cases h u w with h0 | ⟨_, hhalf⟩
  · simp [expand, h0]
  · exact absurd hhalf hu

theorem OnePentagon.unit_iff (h : OnePentagon v t p x) (u w : V) :
    1 ≤ expand p x (.inl u) (.inl w) ↔ 1 ≤ x u w := by
  rcases removed_cases h u w with h0 | ⟨h1, hhalf⟩
  · simp [expand, h0]
  · simp [expand, h1, hhalf]
    norm_num

theorem OnePentagon.expand_rows (h : OnePentagon v t p x) (u : V ⊕ Fin 4) :
    ∑ w, expand p x u w = 2 := by
  rw [Fintype.sum_sum_type]
  cases u with
  | inl u =>
    simp only [expand, sum_sub_distrib, ← sum_div, ← Nat.cast_sum]
    rw [h.feasible.row_sum u, sum_removed_eq_sum_spoke p u]
    ring
  | inr i =>
    simp only [expand, ← sum_div, ← Nat.cast_sum]
    have h4 : ((∑ w, spoke p w i + ∑ j, Pent.inner i j : ℕ) : ℝ) = 4 := by
      exact_mod_cast sum_spoke_add_inner p i
    rw [Nat.cast_add] at h4
    linarith

theorem OnePentagon.expand_nn (h : OnePentagon v t p x) (u w : V ⊕ Fin 4) :
    0 ≤ expand p x u w := by
  cases u with
  | inl u =>
    cases w with
    | inl w =>
      rcases removed_cases h u w with h0 | ⟨h1, hhalf⟩
      · simpa [expand, h0] using h.feasible.nonneg u w
      · simp [expand, h1, hhalf]
    | inr i =>
      simp only [expand]
      positivity
  | inr i =>
    cases w with
    | inl w =>
      simp only [expand]
      positivity
    | inr j =>
      simp only [expand]
      positivity

theorem OnePentagon.expand_symm (h : OnePentagon v t p x) (u w : V ⊕ Fin 4) :
    expand p x u w = expand p x w u := by
  cases u with
  | inl u =>
    cases w with
    | inl w =>
      simp only [expand, removed, h.feasible.symm u w]
      rw [edgeUse_symm (p 1) (p 2) u w, edgeUse_symm (p 2) (p 3) u w,
        edgeUse_symm (p 4) (p 0) u w]
    | inr i => rfl
  | inr i =>
    cases w with
    | inl w => rfl
    | inr j =>
      simp only [expand, Pent.inner]
      rw [edgeUse_symm (0 : Fin 4) 1 i j, edgeUse_symm (1 : Fin 4) 2 i j,
        edgeUse_symm (2 : Fin 4) 3 i j]

theorem OnePentagon.expand_diag (h : OnePentagon v t p x) (u : V ⊕ Fin 4) :
    expand p x u u = 0 := by
  cases u with
  | inl u =>
    have h0 := h.feasible.diag_zero u
    rw [h.expand_eq (by rw [h0]; norm_num), h0]
  | inr i =>
    fin_cases i <;> simp [expand, Pent.inner, edgeUse]

#print axioms OnePentagon.expand_eq
#print axioms OnePentagon.unit_iff
#print axioms OnePentagon.expand_rows
#print axioms OnePentagon.expand_nn
#print axioms OnePentagon.expand_symm
#print axioms OnePentagon.expand_diag

end SquareAxes
