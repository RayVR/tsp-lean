import FactorSwaps.ReturnConflict

/-!
# A joint count for all three pairs in a triple

The exchange keeps one pair fixed. A short cycle in a second pair
usually leaves two longer cycles in the other pairs after the exchange.
If one is short, a cycle with more than ten vertices pays for the exception.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y : Finset E} {A B P T : Finset V} {u v : V}
    {k l : E → Fin 4} {e : E}

private def mark (d n : ℕ) : ℕ := if n ≤ d then 1 else 0

private theorem conflict_count {a b c d f : ℕ}
    (h₁ : a ≤ 8 → b ≤ 6 → 10 ≤ d)
    (h₂ : a ≤ 8 → b ≤ 6 → f ≤ 6 → 10 < d ∨ 10 < c) :
    mark 6 d + mark 6 f + mark 6 a * mark 6 b + mark 10 d + mark 10 c ≤
      3 + mark 6 f * mark 6 d := by
  unfold mark
  split_ifs <;> omega

private theorem switch_marks {a b d : ℕ}
    (h₁ : a ≤ 8 → b ≤ 6 → 10 ≤ d) :
    mark 6 a + mark 6 b + mark 6 d ≤ 2 ∧ mark 8 a + mark 6 b + mark 8 d ≤ 2 := by
  unfold mark
  split_ifs <;> omega

private theorem fee_marks (n : ℕ) :
    lengthFee n = 10 + 2 * mark 10 n + 3 * mark 8 n + 5 * mark 6 n := by
  unfold lengthFee mark
  split_ifs <;> omega

private def alpha (v : V) (k : Coloring g) (d : ℕ) :=
  mark d (cell g (firstPair k.val) v).card

private def beta (v : V) (k : Coloring g) (d : ℕ) :=
  mark d (cell g (nextPair k.val) v).card

private def gamma (v : V) (k : Coloring g) (d : ℕ) :=
  beta v (permute g (Equiv.swap 0 1) k) d

private theorem beta_sum (g : E → V × V) (v : V) (d : ℕ) :
    ∑ k : Coloring g, beta v k d = ∑ k : Coloring g, alpha v k d := by
  refine Fintype.sum_equiv (permute g (Equiv.swap 1 2)) _ _ fun k => ?_
  have he : nextPair k.val = firstPair (Equiv.swap 1 2 ∘ k.val) := by
    ext e
    rw [next_iff,first_iff]
    simp only [Function.comp_apply]
    generalize k.val e = x
    revert x
    decide
  unfold beta
  rw [he]
  rfl

private theorem gamma_sum (g : E → V × V) (v : V) (d : ℕ) :
    ∑ k : Coloring g, gamma v k d = ∑ k : Coloring g, alpha v k d := by
  rw [← beta_sum]
  exact Equiv.sum_comp (permute g (Equiv.swap 0 1)) (fun k => beta v k d)

private theorem product_sum (g : E → V × V) (v : V) :
    ∑ k : Coloring g, gamma v k 6 * beta v k 6 =
      ∑ k : Coloring g, alpha v k 6 * beta v k 6 := by
  refine Fintype.sum_equiv (permute g (Equiv.swap 0 2)) _ _ fun k => ?_
  have he : nextPair (Equiv.swap 0 1 ∘ k.val) = firstPair (Equiv.swap 0 2 ∘ k.val) := by
    ext e
    rw [next_iff,first_iff]
    simp only [Function.comp_apply]
    generalize k.val e = x
    revert x
    decide
  have hf : nextPair k.val = nextPair (Equiv.swap 0 2 ∘ k.val) := by
    ext e
    rw [next_iff,next_iff]
    simp only [Function.comp_apply]
    generalize k.val e = x
    revert x
    decide
  change mark 6 (cell g (nextPair (Equiv.swap 0 1 ∘ k.val)) v).card *
    mark 6 (cell g (nextPair k.val) v).card = _
  rw [he,hf]
  rfl

private theorem ten_after (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : (cell g (firstPair k) v).card ≤ 8)
    (hb : (cell g (nextPair k) v).card ≤ 6) :
    10 ≤ (cell g (nextPair (exchange g v k)) v).card := by
  have h := hg.exchange_length hl hp hb
    (six_common hg hl hp (cell_closed _ _ _) (cell_closed _ _ _) ha hb)
  omega

/-- At each vertex the number of six-cycles in one pair, plus the number of
cycles of length at most ten in that pair, is at most three halves of the total. -/
theorem Girth.joint_count (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    2 * (∑ k : Coloring g, if (cell g (firstPair k.val) v).card ≤ 6 then 1 else 0) +
    2 * (∑ k : Coloring g, if (cell g (firstPair k.val) v).card ≤ 10 then 1 else 0) ≤
      3 * Fintype.card (Coloring g) := by
  let s := localSwap v hl
  have h (k : Coloring g) :
      beta v (s k) 6 + gamma v (s k) 6 + alpha v k 6 * beta v k 6 +
        beta v (s k) 10 + gamma v k 10 ≤ 3 + gamma v (s k) 6 * beta v (s k) 6 :=
    conflict_count (ten_after (v := v) hg hl k.property) (hg.two_returns hl k.property)
  have hs := sum_le_sum (s := univ) fun k _ => h k
  have h₁ := Equiv.sum_comp s (fun k => beta v k 6)
  have h₂ := Equiv.sum_comp s (fun k => gamma v k 6)
  have h₃ := Equiv.sum_comp s (fun k => beta v k 10)
  have h₄ := Equiv.sum_comp s (fun k => gamma v k 6 * beta v k 6)
  simp only [sum_add_distrib,h₁,h₂,h₃,h₄,beta_sum,gamma_sum,product_sum,sum_const,smul_eq_mul,
    card_univ] at hs
  change 2 * (∑ k : Coloring g, alpha v k 6) + 2 * (∑ k : Coloring g, alpha v k 10) ≤ _
  omega

/-- The mean charge in a given color pair is at most seventeen units out of 120. -/
theorem Girth.return_fee (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    ∑ k : Coloring g, lengthFee (cell g (firstPair k.val) v).card ≤
      17 * Fintype.card (Coloring g) := by
  let s := localSwap v hl
  have h (k : Coloring g) :
      alpha v k 6 + beta v k 6 + beta v (s k) 6 ≤ 2 ∧
      alpha v k 8 + beta v k 6 + beta v (s k) 8 ≤ 2 :=
    switch_marks (ten_after (v := v) hg hl k.property)
  have h₆ := sum_le_sum (s := univ) fun k _ => (h k).1
  have h₈ := sum_le_sum (s := univ) fun k _ => (h k).2
  have h₁ := Equiv.sum_comp s (fun k => beta v k 6)
  have h₂ := Equiv.sum_comp s (fun k => beta v k 8)
  have h₁₀ : 2 * (∑ k : Coloring g, alpha v k 6) + 2 * (∑ k : Coloring g, alpha v k 10) ≤
      3 * Fintype.card (Coloring g) := hg.joint_count hl v
  have hfee (k : Coloring g) : lengthFee (cell g (firstPair k.val) v).card =
      10 + 2 * alpha v k 10 + 3 * alpha v k 8 + 5 * alpha v k 6 := fee_marks _
  simp only [sum_add_distrib,h₁,h₂,beta_sum,sum_const,smul_eq_mul,card_univ] at h₆ h₈
  simp only [hfee,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ]
  omega

#print axioms Girth.joint_count
#print axioms Girth.return_fee

end
end RailBridge.FactorSwap
