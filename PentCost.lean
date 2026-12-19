import OnePentagon

/-!
# Local cuts of a pentagon and three triangles

All costs in this file count units of one half.
A cut on the outer ports can extend to the four new vertices.
-/

namespace SquareAxes.Pent

open Finset

def side (a b : Bool) : ℕ := if a = b then 0 else 1

def cost (b : Fin 5 → Bool) : ℕ := ∑ i, side (b i) (b (i+1))

def triple (a b c : Bool) : ℕ := side a b + side b c + side c a

def tree (b : Fin 5 → Bool) (d : Fin 4 → Bool) : ℕ :=
  triple (b 0) (b 1) (d 0) + triple (d 1) (b 2) (d 2) + triple (d 3) (b 3) (b 4) +
  2 * side (d 0) (d 1) + 2 * side (d 2) (d 3)

def adjacent (i : Fin 5) (b : Fin 5 → Bool) : Prop :=
  ∀ j, b j = decide (j = i ∨ j = i+1)

def small (b : Fin 5 → Bool) : Prop :=
  ∃ i c, ∀ j, j ≠ i → b j = c

def preserves (b : Fin 5 → Bool) : Prop := ∃ d, tree b d = cost b

lemma cost_eq (b : Fin 5 → Bool) :
    cost b = side (b 0) (b 1) + side (b 1) (b 2) + side (b 2) (b 3) +
      side (b 3) (b 4) + side (b 4) (b 0) := by
  simp [cost, Fin.sum_univ_five]

lemma side_symm (a b : Bool) : side a b = side b a := by
  cases a <;> cases b <;> rfl

private lemma side_tri (a b c : Bool) : side a c ≤ side a b + side b c := by
  cases a <;> cases b <;> cases c <;> decide

private lemma fun5_eq (b : Fin 5 → Bool) : b = ![b 0, b 1, b 2, b 3, b 4] := by
  funext i
  fin_cases i <;> rfl

theorem dominates (b : Fin 5 → Bool) (d : Fin 4 → Bool) : cost b ≤ tree b d := by
  have h12 : side (b 1) (b 2) ≤ side (b 1) (d 0) + side (d 0) (d 1) + side (d 1) (b 2) := by
    have h1 := side_tri (b 1) (d 0) (b 2)
    have h2 := side_tri (d 0) (d 1) (b 2)
    omega
  have h23 : side (b 2) (b 3) ≤ side (b 2) (d 2) + side (d 2) (d 3) + side (d 3) (b 3) := by
    have h1 := side_tri (b 2) (d 2) (b 3)
    have h2 := side_tri (d 2) (d 3) (b 3)
    omega
  have h40 : side (b 4) (b 0) ≤
      side (b 4) (d 3) + side (d 3) (d 2) + side (d 2) (d 1) + side (d 1) (d 0) + side (d 0) (b 0) := by
    have h1 := side_tri (b 4) (d 3) (b 0)
    have h2 := side_tri (d 3) (d 2) (b 0)
    have h3 := side_tri (d 2) (d 1) (b 0)
    have h4 := side_tri (d 1) (d 0) (b 0)
    omega
  have hs01 := side_symm (d 1) (d 0)
  have hs23 := side_symm (d 3) (d 2)
  rw [cost_eq, tree, triple, triple, triple]
  omega

theorem extra (c : Bool) (d : Fin 4 → Bool) (hd : ∃ i, d i ≠ c) : 4 ≤ tree (fun _ => c) d := by
  have h : ∀ c d0 d1 d2 d3 : Bool, (d0 ≠ c ∨ d1 ≠ c ∨ d2 ≠ c ∨ d3 ≠ c) →
      4 ≤ triple c c d0 + triple d1 c d2 + triple d3 c c +
        2 * side d0 d1 + 2 * side d2 d3 := by
    decide
  rcases hd with ⟨i, hi⟩
  refine h c (d 0) (d 1) (d 2) (d 3) ?_
  fin_cases i <;> simp_all

theorem cost_zero {b : Fin 5 → Bool} (h : cost b = 0) : ∀ i j, b i = b j := by
  have h0 : ∀ a0 a1 a2 a3 a4 : Bool,
      side a0 a1 + side a1 a2 + side a2 a3 + side a3 a4 + side a4 a0 = 0 →
      a0 = a1 ∧ a1 = a2 ∧ a2 = a3 ∧ a3 = a4 := by
    decide
  rw [cost_eq] at h
  obtain ⟨h01, h12, h23, h34⟩ := h0 (b 0) (b 1) (b 2) (b 3) (b 4) h
  have hall : ∀ i : Fin 5, b i = b 0 := by
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
    · exact (((h01.trans h12).trans h23).trans h34).symm
  intro i j
  rw [hall i, hall j]

theorem cost_pos {b : Fin 5 → Bool} {i j : Fin 5} (h : b i ≠ b j) : 2 ≤ cost b := by
  have hne0 : cost b ≠ 0 := fun h0 => h (cost_zero h0 i j)
  have hne1 : ∀ a0 a1 a2 a3 a4 : Bool,
      side a0 a1 + side a1 a2 + side a2 a3 + side a3 a4 + side a4 a0 ≠ 1 := by
    decide
  have h1 : cost b ≠ 1 := by
    rw [cost_eq]
    exact hne1 (b 0) (b 1) (b 2) (b 3) (b 4)
  omega

theorem cost_cases {b : Fin 5 → Bool} (h : cost b ≤ 2) :
    small b ∨ ∃ i, adjacent i b ∨ adjacent i (fun j => !b j) := by
  have hvec : ∀ a0 a1 a2 a3 a4 : Bool,
      side a0 a1 + side a1 a2 + side a2 a3 + side a3 a4 + side a4 a0 ≤ 2 →
      (∃ i c, ∀ j : Fin 5, j ≠ i → (![a0, a1, a2, a3, a4] : Fin 5 → Bool) j = c) ∨
      ∃ i : Fin 5,
        (∀ j : Fin 5, (![a0, a1, a2, a3, a4] : Fin 5 → Bool) j = decide (j = i ∨ j = i + 1)) ∨
        (∀ j : Fin 5, (!((![a0, a1, a2, a3, a4] : Fin 5 → Bool) j)) = decide (j = i ∨ j = i + 1)) := by
    decide
  rw [cost_eq] at h
  have hres := hvec (b 0) (b 1) (b 2) (b 3) (b 4) h
  rw [← fun5_eq b] at hres
  exact hres

theorem small_preserves {b : Fin 5 → Bool} (h : small b) : preserves b := by
  rcases h with ⟨i, c, hc⟩
  refine ⟨fun _ => c, ?_⟩
  have haux : ∀ (i : Fin 5) (c x : Bool),
      let f : Fin 5 → Bool := fun j => if j = i then x else c
      tree f (fun _ => c) =
        side (f 0) (f 1) + side (f 1) (f 2) + side (f 2) (f 3) +
          side (f 3) (f 4) + side (f 4) (f 0) := by
    decide
  have hfb : b = fun j => if j = i then b i else c := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, hc j hj]
  rw [cost_eq, hfb]
  exact haux i c (b i)

theorem pair_preserves {b : Fin 5 → Bool} {i : Fin 5} (hi : i = 0 ∨ i = 3) (ha : adjacent i b) :
    preserves b := by
  refine ⟨fun _ => false, ?_⟩
  have hb : b = fun j => decide (j = i ∨ j = i + 1) := funext ha
  rw [hb, cost_eq]
  rcases hi with rfl | rfl <;> decide

#print axioms dominates
#print axioms extra
#print axioms cost_zero
#print axioms cost_pos
#print axioms cost_cases
#print axioms small_preserves
#print axioms pair_preserves

end SquareAxes.Pent
