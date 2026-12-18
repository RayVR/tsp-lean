import OddBudget
import TipMajority

/-!
# Two terminal cuts and the parity of the other splits
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B : Finset V} {L R K : Multiset (Finset V)} {q : V → ℕ}
    {k : ℕ}

/-- Move one copy of each of two terminal cuts to the leaf weights. -/
def extendLeaves (q : V → ℕ) (A B : Finset V) (i : V) : ℕ :=
  q i + (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0)

omit [Fintype V] in
theorem extendLeaves_even
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (i j : V) :
    Even (lengthSum R i j + extendLeaves q A B i + extendLeaves q A B j) := by
  have h := Nat.even_iff.mp (he i j)
  rw [hD] at h
  rw [Nat.even_iff]
  by_cases h1 : i ∈ A <;> by_cases h2 : j ∈ A <;> by_cases h3 : i ∈ B <;>
    by_cases h4 : j ∈ B <;> simp [extendLeaves,across,h1,h2,h3,h4] at h ⊢ <;> omega

theorem extendLeaves_mass (q : V → ℕ)
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i)) :
    leafOddMass (extendLeaves q A B) = leafOddMass q + A.card + B.card := by
  have h (v : V) : ((extendLeaves q A B v % 2 : ℕ) : ℝ) =
      ((q v % 2 : ℕ) : ℝ) + (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) := by
    by_cases h1 : v ∈ A
    · have h2 : v ∉ B := disjoint_left.mp hab h1
      have hv := Nat.even_iff.mp (hev v (mem_union_left _ h1))
      simp [extendLeaves,h1,h2,Nat.add_mod,hv]
    by_cases h2 : v ∈ B
    · have hv := Nat.even_iff.mp (hev v (mem_union_right _ h2))
      simp [extendLeaves,h1,h2,Nat.add_mod,hv]
    simp [extendLeaves,h1,h2]
  simp only [leafOddMass,h,sum_add_distrib]
  simp

omit [Fintype V] in
private theorem extend_edge
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (i j : V) (hA : i ∉ A ∨ j ∉ A) (hB : i ∉ B ∨ j ∉ B) :
    lengthSum R i j + extendLeaves q A B i + extendLeaves q A B j =
      lengthSum L i j + q i + q j := by
  rw [hD]
  have h (S : Finset V) (hs : i ∉ S ∨ j ∉ S) :
      across S i j = (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [across]
  rw [h A hA,h B hB]
  unfold extendLeaves
  omega

omit [Fintype V] in
theorem no_majority_error
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (q : V → ℕ) (k : ℕ) {a b c : V}
    (hA : hits A a b c < 2) (hB : hits B a b c < 2) :
    triError k (extendLeaves q A B) (lengthSum R) a b c =
      triError k q (lengthSum L) a b c := by
  have h (S : Finset V) (hs : hits S a b c < 2) :
      (a ∉ S ∨ b ∉ S) ∧ (a ∉ S ∨ c ∉ S) ∧ (b ∉ S ∨ c ∉ S) := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
      simp [hits,ha,hb,hc] at hs ⊢
  obtain ⟨ha,hb,hc⟩ := h A hA
  obtain ⟨ha',hb',hc'⟩ := h B hB
  unfold triError armError armPrice
  rw [extend_edge (q := q) hD a b ha ha',extend_edge (q := q) hD a c hb hb',
    extend_edge (q := q) hD b c hc hc']

omit [Fintype V] in
theorem extendLeaves_fixed (q : V → ℕ) {i : V} (hi : i ∉ A ∪ B) :
    extendLeaves q A B i = q i := by
  simp only [mem_union,not_or] at hi
  simp [extendLeaves,hi.1,hi.2]

omit [Fintype V] in
theorem extendLeaves_odd (q : V → ℕ)
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i)) {i : V} (hi : i ∈ A ∪ B) :
    extendLeaves q A B i % 2 = 1 := by
  have h := Nat.even_iff.mp (hev _ hi)
  rcases mem_union.mp hi with hA|hB
  · simp [extendLeaves,hA,disjoint_left.mp hab hA,Nat.add_mod,h]
  · simp [extendLeaves,hB,disjoint_left.mp hab.symm hB,Nat.add_mod,h]

omit [Fintype V] in
theorem marked_separation
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i))
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    {i j : V} (hi : i ∉ A ∪ B) (hei : Even (q i)) (hj : j ∈ A ∪ B) :
    0 < lengthSum K i j := by
  have h := Nat.even_iff.mp (extendLeaves_even hD he i j)
  rw [extendLeaves_fixed q hi] at h
  have h1 := extendLeaves_odd q hab hev hj
  have h2 := Nat.even_iff.mp hei
  rw [hlen]
  omega

#print axioms extendLeaves_mass
#print axioms no_majority_error
#print axioms marked_separation
end
end HalfCuts
