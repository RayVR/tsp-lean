import TriangleLeg
import TreeMetric

/-!
# Median charges and the two shores of a split

Each shore has a slack. The sum counts each triple at most one time.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The slack in the bound for triples in one shore. -/
def shoreSlack (U : V → V → V → ℝ) (A : Finset V) : ℝ :=
  A.card - 2 - weigh U (contained A)

theorem shoreSlack_nonneg (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    0 ≤ shoreSlack U A := sub_nonneg.mpr (weigh_contained hu ha)

theorem shoreSlack_sum (hu : TripleWeights U) (A : Finset V) :
    shoreSlack U A + shoreSlack U Aᶜ = spare U A := by
  have hc := hits_mass hu Aᶜ
  rw [compl_compl] at hc
  unfold shoreSlack spare
  linarith [hits_mass hu A]

theorem weigh_majority (hu : TripleWeights U) (A : Finset V) :
    weigh U (contained A + sends Aᶜ) =
      A.card + shoreSlack U A - shoreSlack U Aᶜ := by
  have hc := hits_mass hu Aᶜ
  rw [compl_compl] at hc
  rw [map_add]
  unfold shoreSlack
  linarith [hits_mass hu A]

theorem weigh_two_inside (hu : TripleWeights U) (A : Finset V) :
    weigh U (sends Aᶜ) = 2 + 2 * shoreSlack U A - shoreSlack U Aᶜ := by
  have h := weigh_majority hu A
  rw [map_add] at h
  unfold shoreSlack at *
  linarith

omit [Fintype V] in
theorem hits_union_add {A B : Finset V} (hd : Disjoint A B) (a b c : V) :
    hits (A ∪ B) a b c = hits A a b c + hits B a b c := by
  have he (i : V) : (if i ∈ A ∪ B then 1 else 0 : ℕ) =
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) := by
    by_cases hi : i ∈ A
    · simp [hi,disjoint_left.mp hd hi]
    simp [hi]
  simp only [hits,he]
  omega

omit [Fintype V] in
theorem hits_range (A : Finset V) (a b c : V) : hits A a b c ≤ 3 := by
  unfold hits
  split_ifs <;> decide

/-- A triple with a vertex at the median contributes only to the cell of that vertex. -/
def medianAt (D : V → V → ℕ) (B : Finset V) (a b c : V) : Prop :=
  (a ∈ B ∧ D a b + D a c = D b c) ∨
  (b ∈ B ∧ D b a + D b c = D a c) ∨
  (c ∈ B ∧ D c a + D c b = D a b)

def medianError (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) (B : Finset V) (a b c : V) : ℝ :=
  open Classical in
  if medianAt D B a b c then triError k q D a b c else 0

omit [Fintype V] [DecidableEq V] in
theorem medianError_nonneg (k : ℕ) (q : V → ℕ) (D : V → V → ℕ)
    (B : Finset V) (a b c : V) : 0 ≤ medianError k q D B a b c := by
  unfold medianError
  split
  · exact triError_nonneg _ _ _ _ _ _
  exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem medianAt_unique {D : V → V → ℕ} (hs : ∀ i j, D i j = D j i)
    (h0 : ∀ i, D i i = 0) {B C : Finset V} {a b c : V}
    (hB : medianAt D B a b c) (hC : medianAt D C a b c) :
    ∃ i ∈ B, ∃ j ∈ C, D i j = 0 := by
  have hab := hs a b
  have hac := hs a c
  have hbc := hs b c
  rcases hB with ⟨ha,ha'⟩ | ⟨hb,hb'⟩ | ⟨hc,hc'⟩ <;>
    rcases hC with ⟨ha₁,ha₂⟩ | ⟨hb₁,hb₂⟩ | ⟨hc₁,hc₂⟩
  · exact ⟨_,ha,_,ha₁,h0 _⟩
  · exact ⟨_,ha,_,hb₁,by omega⟩
  · exact ⟨_,ha,_,hc₁,by omega⟩
  · exact ⟨_,hb,_,ha₁,by omega⟩
  · exact ⟨_,hb,_,hb₁,h0 _⟩
  · exact ⟨_,hb,_,hc₁,by omega⟩
  · exact ⟨_,hc,_,ha₁,by omega⟩
  · exact ⟨_,hc,_,hb₁,by omega⟩
  · exact ⟨_,hc,_,hc₁,h0 _⟩

omit [DecidableEq V] in
theorem medianError_sum (hu : TripleWeights U) (k : ℕ) (q : V → ℕ)
    (D : V → V → ℕ) (hs : ∀ i j, D i j = D j i) (h0 : ∀ i, D i i = 0)
    (F : Finset (Finset V))
    (hsep : ∀ B ∈ F, ∀ C ∈ F, ∀ i ∈ B, ∀ j ∈ C, D i j = 0 → B = C) :
    ∑ B ∈ F, weigh U (medianError k q D B) ≤ weigh U (triError k q D) := by
  rw [← map_sum]
  apply weigh_le hu
  intro a b c
  simp only [sum_apply]
  by_cases h : ∃ B ∈ F, medianAt D B a b c
  · obtain ⟨B,hB,hb⟩ := h
    rw [sum_eq_single_of_mem B hB]
    · simp [medianError,hb]
    intro C hC hc
    have hn : ¬ medianAt D C a b c := by
      intro he
      obtain ⟨i,hi,j,hj,hij⟩ := medianAt_unique hs h0 he hb
      exact hc (hsep C hC B hB i hi j hj hij)
    simp [medianError,hn]
  push_neg at h
  rw [sum_eq_zero (fun B hB => by simp [medianError,h B hB])]
  exact triError_nonneg _ _ _ _ _ _


#print axioms medianError_sum
end
end HalfCuts
