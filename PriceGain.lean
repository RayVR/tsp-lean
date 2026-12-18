import ReducedTrees

/-!
# A violation with minimum rounding gap
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {k : ℕ} {M : Multiset (Finset V)}

/-- A potential that limits the price increase also limits the number of new splits. -/
theorem price_gain_bound (hx : SubtourFeasible x) (hk : 0 < k)
    (hbad : objective (treePrice M k) x < ((M.card ⌈/⌉ k : ℕ) : ℝ))
    (hmin : ∀ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) →
      (∀ a b, Even (lengthSum L a b)) →
      objective (treePrice L k) x < ((L.card ⌈/⌉ k : ℕ) : ℝ) →
      k * (M.card ⌈/⌉ k) - M.card ≤ k * (L.card ⌈/⌉ k) - L.card)
    (K : Multiset (Finset V)) (hK : ∀ S ∈ K, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum K a b)) (p : V → ℕ)
    (h : ∀ a b, x a b ≠ 0 →
      treePrice K k a b ≤ treePrice M k a b + (p a + (p b : ℝ))) :
    K.card ≤ M.card + 2 * k * ∑ v, p v := by
  have hp : objective (treePrice K k) x ≤ objective (treePrice M k) x +
      2 * ∑ v, (p v : ℝ) := by
    rw [← objective_potential hx.symm hx.row_sum (fun v => (p v : ℝ)), ← objective_add]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
      (by norm_num)
    by_cases hz : x a b = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (h a b hz) (hx.nonneg _ _)
  have ht : objective (treePrice K k) x <
      (((M.card ⌈/⌉ k + 2 * ∑ v, p v : ℕ)) : ℝ) := by
    push_cast
    linarith
  by_contra! hn
  have hm : M.card ≤ k * (M.card ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hle : M.card ⌈/⌉ k + 2 * ∑ v, p v ≤ K.card ⌈/⌉ k := by
    rw [show 2 * k * ∑ v, p v = k * (2 * ∑ v, p v) by ring] at hn
    rw [← ceilDiv_add_mul _ _ _ hk,ceilDiv_le_iff_le_mul hk]
    exact hn.le.trans ((ceilDiv_le_iff_le_mul hk).mp le_rfl)
  have hbadK := ht.trans_le (Nat.cast_le.mpr hle)
  have hminK := hmin K hK he hbadK
  have hfloor := (split_floor hx K hK).trans (tree_floor hx hk K he)
  have hlt : (K.card : ℝ) < k * (((M.card ⌈/⌉ k + 2 * ∑ v, p v : ℕ)) : ℝ) := by
    linarith only [hfloor,mul_lt_mul_of_pos_left ht (Nat.cast_pos (α := ℝ) |>.mpr hk)]
  have hlt' : K.card < k * (M.card ⌈/⌉ k + 2 * ∑ v, p v) := by exact_mod_cast hlt
  have hbound := Nat.mul_le_mul_left k ((ceilDiv_le_iff_le_mul hk).mpr hlt'.le)
  rw [mul_add,show k * (2 * ∑ v, p v) = 2 * k * ∑ v, p v by ring] at hlt' hbound
  omega

private theorem raised_length {d p a b t : ℕ} (hk : 0 < k)
    (hd : Even d) (hp : Even (p + a + b))
    (ht : t = d + p + (2*k - 1) * a + (2*k - 1) * b) :
    Even t ∧ t + a + b = d + p + 2*k*(a+b) := by
  have hq : t + a + b = d + p + 2*k*(a+b) := by
    rw [ht,Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_add]
    have ha := Nat.le_mul_of_pos_left a (by omega : 0 < 2*k)
    have hb := Nat.le_mul_of_pos_left b (by omega : 0 < 2*k)
    omega
  refine ⟨?_,hq⟩
  rw [mul_assoc] at hq
  rw [Nat.even_iff] at hp hd ⊢
  omega

private theorem raised_price {d p a b t : ℕ} (hk : 0 < k)
    (hd : Even d) (ht : t + a + b = d + p + 2*k*(a+b))
    (hle : p ≤ a + b + 2) (hex : k ∣ d/2 → p ≤ a + b) :
    t / 2 ⌈/⌉ k ≤ d / 2 ⌈/⌉ k + (a+b) := by
  have h := (ceilDiv_le_iff_le_mul hk).mp (le_refl (d/2 ⌈/⌉ k))
  rw [ceilDiv_le_iff_le_mul hk,mul_add]
  rw [mul_assoc] at ht
  rw [Nat.even_iff] at hd
  by_cases h0 : d / 2 = k * (d / 2 ⌈/⌉ k)
  · have hi := hex ⟨_, h0⟩
    omega
  omega

/-- An edge with a price on the integer grid has no room for an increase.
Each other edge permits an increase of one unit in its half distance. -/
theorem split_gain_bound (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) (hk : 0 < k)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) (he : ∀ a b, Even (lengthSum M a b))
    (hbad : objective (treePrice M k) x < ((M.card ⌈/⌉ k : ℕ) : ℝ))
    (hmin : ∀ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) →
      (∀ a b, Even (lengthSum L a b)) →
      objective (treePrice L k) x < ((L.card ⌈/⌉ k : ℕ) : ℝ) →
      k * (M.card ⌈/⌉ k) - M.card ≤ k * (L.card ⌈/⌉ k) - L.card)
    (P : Multiset (Finset V)) (hp : ∀ S ∈ P, S.Nonempty ∧ S ≠ univ) (p : V → ℕ)
    (hpar : ∀ a b, Even (lengthSum P a b + p a + p b))
    (h : ∀ a b, x a b ≠ 0 → lengthSum P a b ≤ p a + p b + 2)
    (ht : ∀ a b, x a b ≠ 0 → k ∣ halfDist M a b → lengthSum P a b ≤ p a + p b) :
    P.card ≤ ∑ v, p v := by
  obtain ⟨K,hK,hL,hc⟩ := add_singletons hn (M + P)
    (fun S hS => (Multiset.mem_add.mp hS).elim (hm S) (hp S)) (fun v => (2*k-1) * p v)
  have hd (a b : V) (hab : a ≠ b) :
      Even (lengthSum K a b) ∧ lengthSum K a b + p a + p b =
        lengthSum M a b + lengthSum P a b + 2*k*(p a+p b) := by
    have hs := hL a b hab
    rw [show lengthSum (M+P) a b = lengthSum M a b + lengthSum P a b by
      simp [lengthSum,Multiset.map_add,Multiset.sum_add]] at hs
    exact raised_length hk (he a b) (hpar a b) hs
  have heK (a b : V) : Even (lengthSum K a b) := by
    by_cases hab : a = b
    · simp [hab,lengthSum,across]
    exact (hd a b hab).1
  have hi (a b : V) (hab : x a b ≠ 0) :
      treePrice K k a b ≤ treePrice M k a b + (p a + (p b : ℝ)) := by
    have hne : a ≠ b := fun e => hab (e ▸ hx.diag_zero b)
    unfold treePrice halfDist
    exact_mod_cast raised_price hk (he a b) (hd a b hne).2 (h a b hab) (ht a b hab)
  have hs := price_gain_bound hx hk hbad hmin K hK heK p hi
  rw [Multiset.card_add,← mul_sum,Nat.sub_mul,one_mul] at hc
  omega

#print axioms price_gain_bound
#print axioms split_gain_bound
end
end HalfCuts
