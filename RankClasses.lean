import RankSection
import TightClasses

/-!
# Integer masses on the classes of tight rank constraints

Unions and intersections of tight sets stay tight.
The full set has integer mass from the specified fiber masses.
-/

namespace RailBridge
open Finset

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {r : Finset E → ℕ} {g : E → J} {m : J → ℕ} {x : E → ℝ}

theorem rank_classes (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (hx : x ∈ rankSection r g m) :
    ∃ f : E → Finset (Finset E),
      (∀ a, ∃ z : ℤ, (∑ i ∈ univ.filter (fun i => f i = a), x i) = (z : ℝ)) ∧
      (∀ P, (r P : ℝ) = ∑ i ∈ P, x i → ∀ i ∈ P, ∀ j, f j = f i → j ∈ P) := by
  classical
  let eq (P : Finset E) := (r P : ℝ) = ∑ i ∈ P, x i
  let T := insert (univ : Finset E) (univ.filter eq)
  have me (P) : P ∈ T ↔ P = univ ∨ eq P := by simp [T]
  have he : ∅ ∈ T :=
    (me _).mpr (Or.inr (le_antisymm (hx.2.2 _) (by simp)))
  have hc (P Q) (hP : eq P) (hQ : eq Q) : eq (P ∪ Q) ∧ eq (P ∩ Q) := by
    have h : (r P : ℝ) + r Q ≤ r (P ∪ Q) + (r (P ∩ Q) : ℝ) := by
      exact_mod_cast hr P Q
    have hs : (∑ i ∈ P ∪ Q, x i) + (∑ i ∈ P ∩ Q, x i) = (∑ i ∈ P, x i) + ∑ i ∈ Q, x i := sum_union_inter
    have hu := hx.2.2 (P ∪ Q)
    have hi := hx.2.2 (P ∩ Q)
    unfold eq at hP hQ ⊢
    constructor <;> linarith
  have hclosed (P) (hp : P ∈ T) (Q) (hq : Q ∈ T) : P ∪ Q ∈ T ∧ P ∩ Q ∈ T := by
    rcases (me _).mp hp with rfl | hp'
    · rw [union_eq_left.mpr (subset_univ _), univ_inter]; exact ⟨hp,hq⟩
    rcases (me _).mp hq with rfl | hq'
    · rw [union_eq_right.mpr (subset_univ _), inter_univ]; exact ⟨hq,hp⟩
    exact ⟨(me _).mpr (.inr (hc P Q hp' hq').1), (me _).mpr (.inr (hc P Q hp' hq').2)⟩
  have hz (P) (hp : P ∈ T) : ∃ z : ℤ, ∑ i ∈ P, x i = (z : ℝ) := by
    rcases (me _).mp hp with rfl | h
    · refine ⟨(∑ j, m j : ℕ), ?_⟩
      rw [← sum_fiberwise univ g x]
      simp only [hx.2.1, Int.cast_sum, Int.cast_natCast, Nat.cast_sum]
    exact ⟨r P, by rw [Int.cast_natCast]; exact h.symm⟩
  obtain ⟨f, hf, ht⟩ := tight_classes x T he (mem_insert_self _ _)
    (fun P hp Q hq => (hclosed P hp Q hq).2)
    (fun P hp Q hq => (hclosed P hp Q hq).1) hz
  exact ⟨f, hf, fun P h => ht P ((me _).mpr (.inr h))⟩

omit [DecidableEq E] [Fintype J] in
/-- A fiber with integer mass cannot have only one fractional coordinate. -/
theorem another_fraction (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (g : E → J) (hz : ∀ j, ∃ z : ℤ, (∑ i ∈ univ.filter (fun i => g i = j), x i) = (z : ℝ))
    (i : E) (hi : x i ≠ 0 ∧ x i ≠ 1) :
    ∃ j, (x j ≠ 0 ∧ x j ≠ 1) ∧ j ≠ i ∧ g j = g i := by
  classical
  by_contra hno
  let P := univ.filter (fun j => g j = g i)
  let Q := (P.erase i).filter (fun j => x j = 1)
  have hsum : (∑ j ∈ P.erase i, x j) = (Q.card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun j hj => ?_
    split
    · assumption
    · next h1 =>
      by_contra h0
      exact hno ⟨j, ⟨h0,h1⟩, (mem_erase.mp hj).1, (mem_filter.mp (mem_erase.mp hj).2).2⟩
  obtain ⟨z, hz⟩ := hz (g i)
  have hval := P.sum_erase_add x (show i ∈ P by simp [P])
  rw [hsum] at hval
  change (∑ j ∈ P, x j) = (z : ℝ) at hz
  have h0 := lt_of_le_of_ne (h i).1 (Ne.symm hi.1)
  have h1 := lt_of_le_of_ne (h i).2 hi.2
  have hl : (Q.card : ℤ) < z := by
    exact_mod_cast (show (Q.card : ℝ) < z by linarith)
  have hu : z < (Q.card : ℤ) + 1 := by
    exact_mod_cast (show (z : ℝ) < Q.card + 1 by linarith)
  omega

#print axioms rank_classes
#print axioms another_fraction

end RailBridge
