import GraphTours
import FiberComplements

/-!
# The residual of a graph inequality

All three vertices of each triangle must be in one group.
An edge between different labels of one group has a residual
of one quarter. A missing edge adds one more unit.
-/

namespace GraphTours
open Finset FractionalCuts
noncomputable section

variable {J K : Type} [DecidableEq J] [DecidableEq K]

/-- Group labels keep each triangle in one group. -/
def Groups (g : J → J → Bool) (p : J → K) : Prop :=
  ∀ v a b, g v a = true → g v b = true → g a b = true → p v = p a ∧ p v = p b

def rest (g : J → J → Bool) (p : J → K) (a b : J) : ℝ :=
  if a = b then 0 else (if g a b then 0 else 1) + (if p a = p b then 1/4 else 0)

variable {p : J → K} {g : J → J → Bool}

theorem rest_nonneg (g : J → J → Bool) (p : J → K) (a b : J) :
    0 ≤ rest g p a b := by
  unfold rest
  split_ifs <;> norm_num

private theorem missing_edge {a b : J} (hn : a ≠ b) (hm : g a b ≠ true) :
    1 ≤ rest g p a b := by
  simp only [rest,if_neg hn,if_neg hm]
  split <;> norm_num

theorem group_price (g : J → J → Bool) (p : J → K) (a b : J) :
    edgePrice g a b = rest g p a b +
      (3/4 * (if a = b then 0 else 2) + 1/4 * (if p a = p b then 0 else 2)) / 2 := by
  by_cases h : a = b
  · simp [h,edgePrice,rest]
  · simp only [edgePrice,rest,if_neg h]
    split_ifs <;> norm_num

theorem Groups.perimeter (h : Groups g p) (v a b : J) :
    3/4 * (-(if v ≠ a ∧ v ≠ b ∧ a ≠ b then -1 else 0)) +
    1/4 * (-(if p v ≠ p a ∧ p v ≠ p b ∧ p a ≠ p b then -1 else 0)) ≤
    rest g p v a + rest g p v b + rest g p a b := by
  have h1 := rest_nonneg g p v a
  have h2 := rest_nonneg g p v b
  have h3 := rest_nonneg g p a b
  by_cases hu : v ≠ a ∧ v ≠ b ∧ a ≠ b
  · rw [if_pos hu]
    by_cases ht : g v a = true ∧ g v b = true ∧ g a b = true
    · obtain ⟨ha,hb⟩ := h _ _ _ ht.1 ht.2.1 ht.2.2
      norm_num [rest,hu.1,hu.2.1,hu.2.2,ht.1,ht.2.1,ht.2.2,← ha,← hb]
    have hb : 1 ≤ rest g p v a + rest g p v b + rest g p a b := by
      rcases not_and_or.mp ht with hn|hn
      · linarith [missing_edge (p := p) hu.1 hn]
      rcases not_and_or.mp hn with hn|hn
      · linarith [missing_edge (p := p) hu.2.1 hn]
      · linarith [missing_edge (p := p) hu.2.2 hn]
    split <;> linarith
  · have hn : ¬ (p v ≠ p a ∧ p v ≠ p b ∧ p a ≠ p b) := by
      rintro ⟨ha,hb,hab⟩
      exact hu ⟨fun e => ha (congrArg p e),fun e => hb (congrArg p e),
        fun e => hab (congrArg p e)⟩
    rw [if_neg hu,if_neg hn]
    linarith

#print axioms Groups.perimeter
end
end GraphTours
