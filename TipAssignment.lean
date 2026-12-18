import LegCharge
import TerminalSends

/-!
# Assignment of terminal sends to triangle legs

A triple with one vertex in a terminal shore has a charge of one period on that leg.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The three leg charges cover the contributions of three disjoint neutral tips. -/
theorem tip_assignment {A B C : Finset V} {k : ℕ} (q : V → ℕ)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hc : ∀ i ∈ C, k ∣ q i) (i j l : V) (u v w : ℕ)
    (hleg : ∀ S ∈ ({A, B, C} : Finset (Finset V)),
      (i ∈ S → j ∉ S → l ∉ S → 0 < u) ∧
      (j ∈ S → i ∉ S → l ∉ S → 0 < v) ∧
      (l ∈ S → i ∉ S → j ∉ S → 0 < w)) :
    (hits (Finset.univ.filter fun i ↦ ¬k ∣ q i) i j l : ℝ) +
        (k : ℝ) * (sends A i j l + sends B i j l + sends C i j l) ≤
      ((legCharge k u (q i) + legCharge k v (q j) +
        legCharge k w (q l) : ℕ) : ℝ) := by
  let mark (x y z : V) : ℕ :=
    (if x ∈ A ∧ y ∉ A ∧ z ∉ A then 1 else 0) +
    (if x ∈ B ∧ y ∉ B ∧ z ∉ B then 1 else 0) +
    (if x ∈ C ∧ y ∉ C ∧ z ∉ C then 1 else 0)
  have hmark (x y z : V) : mark x y z ≤ 1 := by
    have hAB : ¬(x ∈ A ∧ x ∈ B) := fun h ↦ Finset.disjoint_left.mp hab h.1 h.2
    have hAC : ¬(x ∈ A ∧ x ∈ C) := fun h ↦ Finset.disjoint_left.mp hac h.1 h.2
    have hBC : ¬(x ∈ B ∧ x ∈ C) := fun h ↦ Finset.disjoint_left.mp hbc h.1 h.2
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp_all [mark]
    all_goals split <;> omega
  have hiA := (hleg A (by simp)).1
  have hiB := (hleg B (by simp)).1
  have hiC := (hleg C (by simp)).1
  have hjA := (hleg A (by simp)).2.1
  have hjB := (hleg B (by simp)).2.1
  have hjC := (hleg C (by simp)).2.1
  have hlA := (hleg A (by simp)).2.2
  have hlB := (hleg B (by simp)).2.2
  have hlC := (hleg C (by simp)).2.2
  have pay (x y z : V) (a : ℕ)
      (hA : x ∈ A → y ∉ A → z ∉ A → 0 < a)
      (hB : x ∈ B → y ∉ B → z ∉ B → 0 < a)
      (hC : x ∈ C → y ∉ C → z ∉ C → 0 < a) :
      (if ¬k ∣ q x then 1 else 0) + k * mark x y z ≤ legCharge k a (q x) := by
    by_cases hd : k ∣ q x
    · by_cases hm : mark x y z = 0
      · simp [hd, hm]
      · have hmle := hmark x y z
        have hmone : mark x y z = 1 := by omega
        have hpos : 0 < a := by
          by_cases h₁ : x ∈ A ∧ y ∉ A ∧ z ∉ A
          · exact hA h₁.1 h₁.2.1 h₁.2.2
          by_cases h₂ : x ∈ B ∧ y ∉ B ∧ z ∉ B
          · exact hB h₂.1 h₂.2.1 h₂.2.2
          by_cases h₃ : x ∈ C ∧ y ∉ C ∧ z ∉ C
          · exact hC h₃.1 h₃.2.1 h₃.2.2
          simp [mark, h₁, h₂, h₃] at hm
        simp [legCharge, hd, hpos, hmone]
    · have hm : mark x y z = 0 := by
        by_cases h₁ : x ∈ A ∧ y ∉ A ∧ z ∉ A
        · exact (hd (ha x h₁.1)).elim
        by_cases h₂ : x ∈ B ∧ y ∉ B ∧ z ∉ B
        · exact (hd (hb x h₂.1)).elim
        by_cases h₃ : x ∈ C ∧ y ∉ C ∧ z ∉ C
        · exact (hd (hc x h₃.1)).elim
        simp [mark, h₁, h₂, h₃]
      simp [legCharge, hd, hm]
  have hpi := pay i j l u hiA hiB hiC
  have hpj := pay j i l v hjA hjB hjC
  have hpl := pay l i j w hlA hlB hlC
  have hsends (S : Finset V) :
      sends S i j l =
        (if i ∈ S ∧ j ∉ S ∧ l ∉ S then 1 else 0) +
        (if j ∈ S ∧ i ∉ S ∧ l ∉ S then 1 else 0) +
        (if l ∈ S ∧ i ∉ S ∧ j ∉ S then 1 else 0) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hl : l ∈ S <;>
      simp [sends, hits, hi, hj, hl]
  have hsendSum : sends A i j l + sends B i j l + sends C i j l =
      ((mark i j l + mark j i l + mark l i j : ℕ) : ℝ) := by
    rw [hsends A, hsends B, hsends C]
    unfold mark
    push_cast
    ring
  have hhits : hits (Finset.univ.filter fun i ↦ ¬k ∣ q i) i j l =
      (if ¬k ∣ q i then 1 else 0) + (if ¬k ∣ q j then 1 else 0) +
        (if ¬k ∣ q l then 1 else 0) := by
    simp [hits]
  have hhitsReal : (hits (Finset.univ.filter fun i ↦ ¬k ∣ q i) i j l : ℝ) =
      ((if ¬k ∣ q i then 1 else 0) + (if ¬k ∣ q j then 1 else 0) +
        (if ¬k ∣ q l then 1 else 0) : ℕ) := by
    exact_mod_cast hhits
  have hnat :
      (if ¬k ∣ q i then 1 else 0) + (if ¬k ∣ q j then 1 else 0) +
          (if ¬k ∣ q l then 1 else 0) +
          k * (mark i j l + mark j i l + mark l i j) ≤
        legCharge k u (q i) + legCharge k v (q j) + legCharge k w (q l) := by
    calc
      _ = ((if ¬k ∣ q i then 1 else 0) + k * mark i j l) +
          ((if ¬k ∣ q j then 1 else 0) + k * mark j i l) +
          ((if ¬k ∣ q l then 1 else 0) + k * mark l i j) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hpi hpj) hpl
  rw [hsendSum, hhitsReal]
  exact_mod_cast hnat

#print axioms tip_assignment

end

end HalfCuts
