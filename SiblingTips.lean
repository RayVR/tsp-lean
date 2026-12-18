import LeafSpacing

/-!
# Two end regions at one tree node

For a single label, two more cuts are necessary if the price error is zero.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B : Finset V} {P : Multiset (Finset V)} {q : V → ℕ} {D : V → V → ℕ}

private def toward (P : Multiset (Finset V)) : V → V → V → ℝ :=
  (P.map fun S => sends Sᶜ).sum

private theorem toward_cons (S : Finset V) (P : Multiset (Finset V)) :
    toward (S ::ₘ P) = sends Sᶜ + toward P := by
  simp [toward]

private theorem toward_nonneg (P : Multiset (Finset V)) (a b c : V) :
    0 ≤ toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [toward]
  | cons S P ih =>
    rw [toward_cons,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    unfold sends
    split <;> linarith

private theorem toward_congr (P : Multiset (Finset V)) {a b c i j l : V}
    (h : ∀ S, hits S i j l = hits S a b c) :
    toward P i j l = toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [toward]
  | cons S P ih => simp [toward_cons,sends,h,ih]

private theorem toward_upper (hu : TripleWeights U) (hP : ∀ S ∈ P, large S) :
    weigh U (toward P) ≤ 2 * P.card + 2 * totalSpare U P := by
  induction P using Multiset.induction_on with
  | empty => simp [toward,totalSpare]
  | cons S P ih =>
    have h := ih (fun T ht => hP T (by simp [ht]))
    have hs := sends_lower hu (hP S (by simp))
    rw [toward_cons,map_add,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    unfold totalSpare spare at *
    rw [Multiset.map_cons,Multiset.sum_cons]
    linarith

private theorem toward_eq {a : V} (h : ∀ S ∈ P, a ∉ S) (b c : V) :
    (lengthSum P a b : ℝ) + lengthSum P a c =
      lengthSum P b c + 2 * toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [lengthSum,toward]
  | cons S P ih =>
    have ha := h S (by simp)
    have hi := ih (fun T ht => h T (by simp [ht]))
    have he : (across S a b : ℝ) + across S a c = across S b c + 2 * sends Sᶜ a b c := by
      by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
        norm_num [across,sends,hits,ha,hb,hc]
    rw [toward_cons]
    simp only [Pi.add_apply,lengthSum,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add] at hi ⊢
    linarith

omit [Fintype V] in
private theorem near_length (hab : Disjoint A B)
    (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : D a b = 2 := by
  have hz : lengthSum P a b = 0 := by
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨S,hS,rfl⟩ := Multiset.mem_map.mp hz
    simp [across,disjoint_left.mp (hp S hS).1 ha,disjoint_left.mp (hp S hS).2 hb]
  simp [hd,hz,across,ha,hb,disjoint_left.mp hab ha,disjoint_left.mp hab.symm hb]

private theorem near_send (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ha : ∀ i ∈ A, 3 ∣ q i) (hb : ∀ i ∈ B, 3 ∣ q i)
    (hab : Disjoint A B) (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b)
    (a b c : V) (hA : hits A a b c = 1)
    (herr : triError 3 q D a b c < 2) :
    hits B a b c = 0 ∧ 2 ≤ toward P a b c + 2 * triError 3 q D a b c := by
  obtain ⟨i,j,l,hi,hj,hl,hh,hu⟩ := sends_witness (k := 3) q hs hA
  have hsmall : triError 3 q D i j l < 2 := hu.trans_lt herr
  have hbi := disjoint_left.mp hab hi
  have hbj : j ∉ B := fun hj' => (not_le.mpr hsmall)
    (neutral_two he (ha _ hi) (hb _ hj') (near_length hab hp hd hi hj'))
  have hbl : l ∉ B := by
    intro hl'
    rw [← triError_right hs q 3 i j l] at hsmall
    exact (not_le.mpr hsmall)
      (neutral_two he (ha _ hi) (hb _ hl') (near_length hab hp hd hi hl'))
  rw [← hh,← toward_congr P hh,← hu]
  refine ⟨by simp [hits,hbi,hbj,hbl],?_⟩
  by_cases h : triError 3 q D i j l < 1
  · have hleg := neutral_leg he h (ha i hi)
    have hpos : D j l + 2 ≤ D i j + D i l := by
      have htri := lengthSum_triangle P j i l
      rw [length_symm P j i] at htri
      simp [hd,across,hi,hj,hl,hbi,hbj,hbl]
      omega
    have heven := he i j
    have heven' := he i l
    have heven'' := he j l
    rw [Nat.even_iff] at heven heven' heven''
    have hsix : (D j l : ℝ) + 6 ≤ D i j + (D i l : ℝ) := by
      exact_mod_cast (show D j l + 6 ≤ D i j + D i l by omega)
    have hcut := toward_eq (P := P) (a := i) (fun S hS => disjoint_left.mp (hp S hS).1 hi) j l
    simp [hd,across,hi,hj,hl,hbi,hbj,hbl] at hsix
    linarith only [hcut,hsix,triError_nonneg 3 q D i j l]
  linarith [toward_nonneg P i j l]

theorem sibling_tips (hu : TripleWeights U)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (hA : large A) (hB : large B)
    (ha : ∀ i ∈ A, 3 ∣ q i) (hb : ∀ i ∈ B, 3 ∣ q i)
    (hab : Disjoint A B) (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hP : ∀ S ∈ P, large S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b) :
    4 ≤ weigh U (triError 3 q D) + spare U A + spare U B + totalSpare U P + (P.card : ℝ) := by
  have hd' (i j : V) : D i j = across B i j + across A i j + lengthSum P i j := by
    rw [hd,add_comm (across A _ _)]
  have h : weigh U ((2:ℝ) • (sends A + sends B)) ≤
      weigh U (toward P + (2:ℝ) • triError 3 q D) := by
    apply weigh_le hu
    intro a b c
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,sends]
    have hn := toward_nonneg P a b c
    by_cases herr : triError 3 q D a b c < 2
    · by_cases h1 : hits A a b c = 1
      · obtain ⟨hz,hl⟩ := near_send hs he ha hb hab hp hd a b c h1 herr
        simpa [h1,hz] using hl
      by_cases h2 : hits B a b c = 1
      · obtain ⟨_,hl⟩ := near_send hs he hb ha hab.symm (fun S hS => (hp S hS).symm)
          hd' a b c h2 herr
        simpa [h1,h2] using hl
      simp [h1,h2]
      exact add_nonneg hn (by exact mul_nonneg (by norm_num) (triError_nonneg 3 q D a b c))
    split_ifs <;> linarith
  simp only [map_add,map_smul,smul_eq_mul] at h
  linarith [sends_lower hu hA,sends_lower hu hB,toward_upper hu hP]

#print axioms sibling_tips
end
end HalfCuts
