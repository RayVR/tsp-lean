import RootSplits

/-!
# Parity on one side of a splice

The left side has even depths. For a fixed attachment on the right,
choose the parity of the left root to pay for the crossing prices.
Use the mean of these bounds. The other side uses ordinary cut bounds.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}

private theorem link_price {l r m d : ℕ} (hl : Even l) (hr : r ≤ m)
    (hp : r % 2 = m % 2) (h : l+r ≤ 2*d+m) (a b : ℕ) :
    ((l/2 + (l/2 + a + (b + (m-r)/2))%2 : ℕ) : ℝ) ≤
      ((d + (d+a+b)%2 : ℕ) : ℝ) + ((m : ℝ)/2 - (r : ℝ)/2) := by
  have hj : ((m : ℝ)/2 - (r : ℝ)/2) = (((m-r)/2 : ℕ) : ℝ) := by
    have hh : (m : ℝ) = (r : ℝ) + 2*(((m-r)/2 : ℕ) : ℝ) := by
      exact_mod_cast (show m = r + 2*((m-r)/2) by omega)
    linarith
  rw [hj]
  norm_cast
  rw [Nat.even_iff] at hl
  omega

theorem even_left (hx : Feasible x) (hy : SubtourFeasible y) (hn : 3 ≤ Fintype.card (Option A))
    (L : Multiset (Finset A)) (R : Multiset (Finset B))
    (hl : ∀ S ∈ L, S.Nonempty) (hr : ∀ S ∈ R, S.Nonempty)
    (m : ℕ) (ho : Odd m) (hL : L.card = m) (hR : R.card = m)
    (heL : ∀ a d, Even (lengthSum L a d)) (heR : ∀ b d, Even (lengthSum R b d))
    (hp : ∀ a, Even (depth L a)) (hq : ∀ b, depth R b % 2 = m % 2)
    (d : A ⊕ B → A ⊕ B → ℕ) (H : A ⊕ B → ℕ)
    (hs : ∀ a b, d (.inr b) (.inl a) = d (.inl a) (.inr b))
    (hll : ∀ a a', d (.inl a) (.inl a') = halfDist L a a')
    (hrr : ∀ b b', d (.inr b) (.inr b') = halfDist R b b')
    (hcross : ∀ a b, depth L a + depth R b ≤ 2*d (.inl a) (.inr b) + m) :
    (m : ℝ)+1 ≤ objective (rounded d H) (splice x y) := by
  have hsym (a b) : rounded d H (.inr b) (.inl a) = rounded d H (.inl a) (.inr b) := by
    simp only [rounded,hs]
    congr 2
    omega
  refine splice_lower hx.1 hy _ hsym (fun b => depth R b / (2 : ℝ)) _ ?_ ?_
  · intro b
    have h := root_parity hx hn L hl heL (hL.symm ▸ ho) hp (fun a => H (.inl a))
      (H (.inr b) + (m-depth R b)/2)
    rw [hL] at h
    refine h.trans (add_le_add ?_ (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right ?_ (hx.1.nonneg _ _)))
    · unfold rounded
      simp only [hll,le_refl]
    · exact link_price (hp a) ((depth_le_card R b).trans_eq hR) (hq b)
        (hcross a b) (H (.inl a)) (H (.inr b))
  · have h := root_value hy R hr heR (fun b => H (.inr b))
    rw [hR] at h
    unfold rounded at h ⊢
    simpa only [hrr] using h

#print axioms even_left
end
end HalfCuts
