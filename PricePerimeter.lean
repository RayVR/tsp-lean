import OddBudget

/-!
# Error at small residual prices

The two prices at one label minus the opposite price
bound the adjusted length at that label from both sides.
A zero edge permits at most one positive adjusted length at its ends.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [DecidableEq V]

theorem length_three_le (L : Multiset (Finset V)) (a b c : V) :
    lengthSum L a b + lengthSum L a c + lengthSum L b c ≤ 2*L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons A L ih =>
    simp only [lengthSum_cons,Multiset.card_cons]
    have hs := split_perimeter A a b c
    split at hs <;> omega

private theorem two_ends (a b P : ℝ) (hP : 0 ≤ P)
    (ha : a ≤ P) (hb : b ≤ P) (h : a + b ≤ 0) :
    max a 0 + max b 0 ≤ P := by
  rcases le_total a 0 with h₁ | h₁
  · rw [max_eq_right h₁,zero_add]
    exact max_le hb hP
  · rw [max_eq_right (show b ≤ 0 by linarith),add_zero]
    exact max_le ha hP

/-- Prices zero, one and two give different lower bounds on the error.
For larger prices, the sum of the three edge equations suffices. -/
theorem price_perimeter (k : ℕ)
    (L : Multiset (Finset V)) (q : V → ℕ) (s : V → ℝ) (f : V → V → ℕ)
    (hc : ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ))
    (W B : ℝ) (hlo : ∀ i, -W ≤ s i)
    (hB : ∀ i j, (lengthSum L i j:ℝ) + s i ≤ B)
    (a b c : V) :
    let F := f a b + f a c + f b c
    let Q := triError k q (lengthSum L) a b c
    let T := max (s a) 0 + max (s b) 0 + max (s c) 0
    (F = 0 → T ≤ Q) ∧
    (F = 1 → (k:ℝ) - W ≤ Q ∧ ∀ z : ℝ,
      min (max (s a) 0) z + min (max (s b) 0) z + min (max (s c) 0) z ≤ 2*z) ∧
    (F = 2 → 2*(k:ℝ) - B ≤ Q) ∧
    (k:ℝ)*F - L.card - T ≤ Q := by
  intro F Q T
  let D := fun i j => (lengthSum L i j:ℝ)
  let e := fun i j => (armError k q (lengthSum L) i j:ℝ)
  have he (i j) : 0 ≤ e i j := Nat.cast_nonneg _
  have hd (i j) : 0 ≤ D i j := Nat.cast_nonneg _
  have ht (i j l) : D i l ≤ D i j + D j l := by
    unfold D
    exact_mod_cast lengthSum_triangle L i j l
  have hs (i j) : D i j = D j i := by unfold D; rw [length_symm L i j]
  have hz (i j) (h : f i j = 0) : s i + s j ≤ 0 := by
    have hh := hc i j
    rw [h,Nat.cast_zero,mul_zero] at hh
    change e i j + D i j + s i + s j = 0 at hh
    linarith only [hh,he i j,hd i j]
  have hq : 2*Q = e a b + e a c + e b c := by
    dsimp only [e,Q,triError]
    ring
  have hn : 0 ≤ Q := triError_nonneg _ _ _ _ _ _
  have hid : (k:ℝ)*F =
      Q + (D a b + D a c + D b c)/2 + (s a + s b + s c) := by
    unfold F
    push_cast
    dsimp only [e,D] at hq ⊢
    linarith only [hc a b,hc a c,hc b c,hq]
  have leg (i j l : V) (hm : 2*Q ≥ e j l)
      (hp : (k:ℝ)*F = Q + (D i j + D i l + D j l)/2 + (s i + s j + s l)) :
      s i - Q ≤ (k:ℝ)*F - 2*k*(f j l:ℝ) ∧ (k:ℝ)*F - 2*k*(f j l:ℝ) ≤ B + Q := by
    have hh : e j l + D j l + s j + s l = 2*k*(f j l:ℝ) := hc j l
    have hj : D i j + s i ≤ B := hB i j
    have hl : D i l + s i ≤ B := hB i l
    constructor
    · linarith only [hp,hh,hm,ht j i l,hs i j]
    · linarith only [hp,hh,hj,hl,he j l,hd j l]
  have ha := leg a b c (by linarith only [hq,he a b,he a c]) hid
  have hb := leg b a c (by linarith only [hq,he a b,he b c])
    (by linarith only [hid,hs a b])
  have hc' := leg c a b (by linarith only [hq,he b c,he a c])
    (by linarith only [hid,hs a c,hs b c])
  have hsum : s a + s b + s c ≤ T :=
    add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hle : D a b + D a c + D b c ≤ 2*(L.card:ℝ) := by
    unfold D
    exact_mod_cast length_three_le L a b c
  have hfull : (k:ℝ)*F - L.card - T ≤ Q := by
    rw [hid]
    dsimp only [T] at hsum ⊢
    linarith only [hsum,hle]
  refine ⟨?_,?_,?_,hfull⟩
  · intro hF
    obtain ⟨hab,hac,hbc⟩ : f a b = 0 ∧ f a c = 0 ∧ f b c = 0 := by unfold F at hF; omega
    simp only [hF,hab,hac,hbc,Nat.cast_zero,mul_zero,sub_zero] at ha hb hc'
    have h₁ : s a ≤ Q := by linarith only [ha.1]
    have h₂ : s b ≤ Q := by linarith only [hb.1]
    have h₃ : s c ≤ Q := by linarith only [hc'.1]
    rcases le_total (s c) 0 with h | h
    · unfold T
      rw [max_eq_right h,add_zero]
      exact two_ends _ _ _ hn h₁ h₂ (hz a b hab)
    unfold T
    rw [max_eq_right (show s a ≤ 0 by linarith only [h,hz a c hac]),
      max_eq_right (show s b ≤ 0 by linarith only [h,hz b c hbc]),zero_add,zero_add]
    exact max_le h₃ hn
  · intro hF
    have h₁ : (k:ℝ) - W ≤ Q := by
      have hh : f a b = 1 ∨ f a c = 1 ∨ f b c = 1 := by unfold F at hF; omega
      rcases hh with h | h | h
      · rw [hF,h,Nat.cast_one] at hc'
        linarith only [hc'.1,hlo c]
      · rw [hF,h,Nat.cast_one] at hb
        linarith only [hb.1,hlo b]
      · rw [hF,h,Nat.cast_one] at ha
        linarith only [ha.1,hlo a]
    refine ⟨h₁,?_⟩
    intro z
    have hmax (i) : min (max (s i) 0) z ≤ z := min_le_right _ _
    have hp (i) (h : s i ≤ 0) : min (max (s i) 0) z ≤ 0 :=
      (min_le_left _ _).trans (max_le h le_rfl)
    have hor : s a ≤ 0 ∨ s b ≤ 0 ∨ s c ≤ 0 := by
      rcases (show f a b = 0 ∨ f a c = 0 by unfold F at hF; omega) with h | h
      · by_contra! ht'
        linarith [hz a b h]
      · by_contra! ht'
        linarith [hz a c h]
    rcases hor with h | h | h
    · linarith only [hp _ h,hmax b,hmax c]
    · linarith only [hp _ h,hmax a,hmax c]
    · linarith only [hp _ h,hmax a,hmax b]
  · intro hF
    have hh : f a b = 0 ∨ f a c = 0 ∨ f b c = 0 := by unfold F at hF; omega
    rcases hh with h | h | h
    · rw [hF,h,Nat.cast_ofNat,Nat.cast_zero] at hc'
      linarith only [hc'.2]
    · rw [hF,h,Nat.cast_ofNat,Nat.cast_zero] at hb
      linarith only [hb.2]
    · rw [hF,h,Nat.cast_ofNat,Nat.cast_zero] at ha
      linarith only [ha.2]

#print axioms price_perimeter


end
end HalfCuts
