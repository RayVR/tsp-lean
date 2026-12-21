import StarPrices

/-!
# A necessary monochrome star for an upper bound on pair separation

On the square of the cycle of order seven, compare the edge one step back
with the edge two steps forward. If each separation rate is at most two thirds,
the mean number of monochrome stars is one ninth or more.
-/

namespace RailBridge.Paired.SevenPair
open Finset

/-- The bit at index i of the first vector colors the edge from i to i+1.
The second vector gives the colors for the steps of length two. -/
def Legal (a b : Fin 7 → Bool) : Prop :=
  ∀ i, Even ((a (i-1)).toNat + (a i).toNat + (b (i-2)).toNat + (b i).toNat)

def mono (a b : Fin 7 → Bool) (i : Fin 7) : Bool :=
  decide (a (i-1) = a i ∧ a i = b (i-2) ∧ b (i-2) = b i)

private theorem parity_bit (a b c d : Bool)
    (h : Even (a.toNat + b.toNat + c.toNat + d.toNat)) :
    ((a ^^ c) ^^ d) = b := by
  revert a b c d
  decide

private theorem word (a b : Fin 7 → Bool) (h : Legal a b) :
    ∃ t : Bool, ∀ i, a i = ((t ^^ b (i-1)) ^^ b i) := by
  let f := fun i => (a i ^^ b (i-1)) ^^ b i
  have hs (i : Fin 7) : f (i-1) = f i := by
    have h2 : i - 1 - 1 = i - 2 := by omega
    unfold f
    rw [h2,← parity_bit _ _ _ _ (h i)]
    exact (show ∀ v w x y : Bool, ((v ^^ w) ^^ x) = ((((v ^^ w) ^^ y) ^^ x) ^^ y) by decide)
      _ _ _ _
  have hc (i : Fin 7) : f i = f 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he := hs i.succ
      rw [show i.succ - 1 = i.castSucc by fin_cases i <;> rfl] at he
      exact he.symm.trans ih
  refine ⟨f 0,fun i => ?_⟩
  rw [← hc i]
  exact (show ∀ u v w : Bool, u = ((((u ^^ v) ^^ w) ^^ v) ^^ w) by decide) _ _ _

private def bad (u v w : Bool) : ℕ := if (u ^^ v) = w then 0 else 1
private def isolate (u v w : Bool) : ℕ := if v = false ∧ u = w then 3 else 0
private def term (u v w : Bool) : ℕ := bad u v w + isolate u v w

private theorem window (a b c d e f g : Bool) :
    5 ≤ term a b c + term b c d + term c d e + term d e f +
      term e f g + term f g a + term g a b := by
  revert a b c d e f g
  decide

#print axioms window

private theorem term_eq (t u v w : Bool) :
    (if ((t ^^ u) ^^ v) = w then 0 else 1 : ℕ) +
      3 * (decide (((t ^^ u) ^^ v) = ((t ^^ v) ^^ w) ∧
        ((t ^^ v) ^^ w) = u ∧ u = w)).toNat = term (t ^^ u) (t ^^ v) (t ^^ w) := by
  revert t u v w
  decide

theorem seven_count {a b : Fin 7 → Bool} (h : Legal a b) :
    5 ≤ ∑ i : Fin 7, ((if a (i-1) = b i then 0 else 1 : ℕ) + 3 * (mono a b i).toNat) := by
  obtain ⟨t,ht⟩ := word a b h
  let z := fun i => t ^^ b i
  have he (i : Fin 7) :
      ((if a (i-1) = b i then 0 else 1 : ℕ) + 3 * (mono a b i).toNat)
        = term (z (i-2)) (z (i-1)) (z i) := by
    simp only [mono,ht,show i - 1 - 1 = i - 2 by omega]
    exact term_eq _ _ _ _
  simp_rw [he]
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero,← add_assoc]
  exact window (z 5) (z 6) (z 0) (z 1) (z 2) (z 3) (z 4)

#print axioms seven_count

/-- State zero must have positive mass at one or more vertices.
The hypotheses do not use the repair set or the rank condition. -/
theorem mono_lower {I : Type} [Fintype I] {p : I → ℝ}
    {a b : I → Fin 7 → Bool} (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (h : ∀ j, Legal (a j) (b j))
    (hu : ∀ i : Fin 7, rate p (fun j => a j (i-1)) (fun j => b j i) ≤ 2/3) :
    (1:ℝ)/9 ≤ ∑ j, p j * ∑ i, ((mono (a j) (b j) i).toNat : ℝ) := by
  have h1 (j) : (5:ℝ) ≤ (∑ i, diff (a j (i-1)) (b j i)) +
      3 * ∑ i, ((mono (a j) (b j) i).toNat : ℝ) := by
    have h0 := Nat.cast_le (α := ℝ) |>.mpr (seven_count (h j))
    simpa only [diff,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_add_distrib,← mul_sum] using h0
  have hc := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hp j)
  simp only [← sum_mul,ht,one_mul,mul_add,sum_add_distrib,mul_left_comm (p _) (3:ℝ),← mul_sum] at hc
  have hy : (∑ j, p j * ∑ i, diff (a j (i-1)) (b j i)) ≤ 7 * (2/3) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => hu i).trans_eq (by norm_num)
  linarith only [hc,hy]

#print axioms mono_lower

/-- The price for the pair at i gives a lower bound for each even division. -/
noncomputable def charge (a b : Fin 7 → Bool) (i : Fin 7) : ℝ := 3 * diff (a (i-1)) (b i) - 2

/-- With no monochrome star, even the first price inequality fails.
Use one response for each split at a root. Its pair has different colors in two of the three responses. -/
theorem split_loss (r : Fin 7) {a b : Fin 3 → Fin 7 → Bool} (h : ∀ s, Legal (a s) (b s))
    (h2 : ∀ s i, mono (a s) (b s) i = false)
    (hr : ∑ s, diff (a s (r-1)) (b s r) = 2) :
    (3:ℝ) ≤ ∑ s, ∑ i ∈ univ.erase r, charge (a s) (b s) i := by
  have hd (s) : 1 ≤ ∑ i, charge (a s) (b s) i := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (seven_count (h s))
    simp only [h2,Bool.toNat_false,mul_zero,add_zero,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,Nat.cast_ofNat] at hc
    simp only [charge,diff,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  have H := sum_le_sum (s := univ) fun s _ => hd s
  have hz : ∑ s, charge (a s) (b s) r = 0 := by
    simp [charge,sum_sub_distrib,← mul_sum,hr]
  simp_rw [← add_sum_erase _ _ (mem_univ r)] at H
  rw [sum_add_distrib,hz,zero_add] at H
  simpa using H

#print axioms split_loss
end RailBridge.Paired.SevenPair
