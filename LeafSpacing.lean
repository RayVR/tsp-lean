import TriangleLeg

/-!
# Prices on each end region

Equal positions have the same distances to all labels.
A nonzero residue gives a lower bound for the price error.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {D : V → V → ℕ} {q : V → ℕ} {A B : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem zero_dist_neutral {a b c : V}
    (he : ∀ i j, Even (D i j + q i + q j))
    (ht : triError 3 q D a b c < 1) (hd : D a b + D a c = D b c) :
    3 ∣ q a := by
  obtain ⟨h1,h2,h3⟩ := exact_triangle (by decide) he ht
  omega

omit [Fintype V] [DecidableEq V] in
theorem edge_error {a b : V} (he : ∀ i j, Even (D i j + q i + q j))
    (h : ¬ 3 ∣ D a b + q a + q b) : 2 ≤ armError 3 q D a b := by
  have ht := arm_total (by decide : 0 < 3) q D a b (he a b)
  have hp := he a b
  rw [Nat.even_iff] at hp
  omega

omit [Fintype V] [DecidableEq V] in
theorem triError_left (hs : ∀ i j, D i j = D j i) (q : V → ℕ) (k : ℕ) (a b c : V) :
    triError k q D b a c = triError k q D a b c := by
  unfold triError
  rw [error_symm hs b a]
  ring

omit [Fintype V] [DecidableEq V] in
theorem triError_right (hs : ∀ i j, D i j = D j i) (q : V → ℕ) (k : ℕ) (a b c : V) :
    triError k q D a c b = triError k q D a b c := by
  unfold triError
  rw [error_symm hs c b]
  ring

omit [Fintype V] in
theorem hits_all {a b c : V} : hits A a b c = 3 ↔ a ∈ A ∧ b ∈ A ∧ c ∈ A := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [hits,ha,hb,hc]

omit [Fintype V] in
theorem hits_mono (h : A ⊆ B) (a b c : V) : hits A a b c ≤ hits B a b c := by
  have ht (v : V) : (if v ∈ A then 1 else 0) ≤ (if v ∈ B then 1 else 0 : ℕ) := by
    split
    · rename_i hv
      simp [h hv]
    exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add (ht a) (ht b)) (ht c)

omit [Fintype V] in
theorem contained_mono (h : A ⊆ B) (a b c : V) : contained A a b c ≤ contained B a b c := by
  unfold contained
  split
  · rename_i h'
    obtain ⟨ha,hb,hc⟩ := hits_all.mp h'
    rw [if_pos (hits_all.mpr ⟨h ha,h hb,h hc⟩)]
  split <;> norm_num

theorem contained_lower (hu : TripleWeights U) (ha : large A) :
    (A.card : ℝ) - 2 - spare U A ≤ weigh U (contained A) := by
  have h := sends_lower hu ha
  unfold spare at *
  linarith [hits_mass hu A]

theorem large_extend (h : A ⊆ B) (ha : large A) (hb : 2 ≤ Bᶜ.card) :
    large B := ⟨ha.1.trans (card_le_card h),hb⟩

#print axioms contained_lower
end
end HalfCuts
