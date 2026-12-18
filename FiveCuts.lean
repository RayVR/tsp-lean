import AdjacentCuts
import OppositeTips

/-!
# The three terminal regions and two other cuts

If the total error is less than one, each inner cut equals its outer cut.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {q : V → ℕ} {D : V → V → ℕ} {P : Multiset (Finset V)} {A B C : Finset V}

theorem spare_compl (U : V → V → V → ℝ) (A : Finset V) :
    spare U Aᶜ = spare U A := by
  simp [spare,add_comm]

theorem totalSpare_eq (hu : TripleWeights U) {M N : Multiset (Finset V)}
    (hc : M.card = N.card) (hd : ∀ i j, lengthSum M i j = lengthSum N i j) :
    totalSpare U M = totalSpare U N := by
  have h := totalSpare_price hu M
  simp_rw [hc,hd] at h
  linarith [totalSpare_price hu N]

omit [Fintype V] in
theorem end_region
    (hab : Disjoint A B) (hac : Disjoint A C) (ht : ∀ S ∈ P, A ⊆ S ∨ Disjoint A S)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b) :
    ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v := by
  intro i hi j hj
  have eq (v : V) : lengthSum P i v = lengthSum P j v := by
    unfold lengthSum
    congr 1
    apply Multiset.map_congr rfl
    intro S hS
    rcases ht S hS with h|h
    · simp [across,h hi,h hj]
    simp [across,disjoint_left.mp h hi,disjoint_left.mp h hj]
  have hbi := disjoint_left.mp hab hi
  have hbj := disjoint_left.mp hab hj
  have hci := disjoint_left.mp hac hi
  have hcj := disjoint_left.mp hac hj
  constructor
  · simp [hd,eq,across,hi,hj,hbi,hbj,hci,hcj,show lengthSum P j j = 0 by
      simp [lengthSum,across]]
  intro v
  simp [hd,eq,across,hi,hj,hbi,hbj,hci,hcj]

private theorem step_five {R T : Finset V}
    (hu : TripleWeights U) (he : ∀ i j, Even (D i j + q i + q j))
    (hs : ∀ i j, D i j = D j i)
    (ha : large A) (hr : large R) (har : A ⊆ R) (hbt : B ⊆ T)
    (hrt : Disjoint R T) (hrc : Disjoint R C)
    (hn : ∀ i ∈ A, 3 ∣ q i)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across R a b + across T a b)
    (hb : weigh U (triError 3 q D) + spare U R + spare U A < 1) : R = A := by
  have hrb := disjoint_of_subset_right hbt hrt
  refine adjacent_equal hu he hs ha hr har hn ?_ ?_ hb
  · intro i hi j hj
    obtain ⟨hi,hia⟩ := mem_sdiff.mp hi
    by_cases h : j ∈ A <;> simp [hd,across,h,hi,hj,hia,disjoint_left.mp hrt hi,
      disjoint_left.mp hrt hj,disjoint_left.mp hrc hi,disjoint_left.mp hrc hj,
      disjoint_left.mp hrb hi,disjoint_left.mp hrb hj]
  intro i hi j hj l hl
  obtain ⟨hi,hia⟩ := mem_sdiff.mp hi
  simp only [hd,across,hi,hj,hia,hl,disjoint_left.mp hrt hi,disjoint_left.mp hrt hj,
    disjoint_left.mp hrc hi,disjoint_left.mp hrc hj,disjoint_left.mp hrb hi,
    disjoint_left.mp hrb hj]
  by_cases h : j ∈ A <;> simp [h]
  omega

theorem five_cuts {R T : Finset V}
    (hu : TripleWeights U) (he : ∀ i j, Even (D i j + q i + q j))
    (hs : ∀ i j, D i j = D j i)
    (ha : large A) (hb : large B) (hc : large C) (hr : large R) (ht : large T)
    (har : A ⊆ R) (hbt : B ⊆ T) (hrt : Disjoint R T) (hrc : Disjoint R C) (htc : Disjoint T C)
    (hna : ∀ i ∈ A, 3 ∣ q i) (hnb : ∀ i ∈ B, 3 ∣ q i)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across R a b + across T a b) :
    1 ≤ weigh U (triError 3 q D) + spare U A + spare U B + spare U C +
      spare U R + spare U T := by
  by_contra! hlt
  have hd' (a b : V) : D a b = across B a b + across A a b + across C a b +
      across T a b + across R a b := by rw [hd]; omega
  have h1 := spare_nonneg hu ha
  have h2 := spare_nonneg hu hb
  have h3 := spare_nonneg hu hc
  have h4 := spare_nonneg hu hr
  have h5 := spare_nonneg hu ht
  have hRa := step_five hu he hs ha hr har hbt hrt hrc hna hd (by linarith)
  have hTb := step_five hu he hs hb ht hbt har hrt.symm htc hnb hd' (by linarith)
  subst R T
  linarith [opposite_tips hu q D he A B C ha hb hc hrt hrc htc hna hnb hd]

#print axioms five_cuts
end
end HalfCuts
