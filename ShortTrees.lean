import RankOneCuts
import TripleStrength

/-!
# Size bounds for violated tree inequalities

A uniform positive cut slack limits the number of large splits in a violated
tree inequality.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  [DecidablePred (large (V := V))] {x : V → V → ℝ}

/-- The minimum slack gives an upper bound on the number of large splits. -/
theorem short_tree {rho : ℝ} (hx : SubtourFeasible x)
    (hlower : ∀ S : Finset V, large S → rho ≤ slack x S)
    {k : ℕ} (hk : 0 < k) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b))
    (hfail : ¬ ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x) :
    rho * ((M.filter large).card : ℝ) <
        ((k * (M.card ⌈/⌉ k) - M.card : ℕ) : ℝ) ∧
      rho * ((M.filter large).card : ℝ) < (k : ℝ) - 1 := by
  classical
  have hslack_nonneg (S : Finset V) (hS : S.Nonempty ∧ S ≠ univ) :
      0 ≤ slack x S := by
    have hcut := hx.subtour S hS.1 hS.2
    unfold slack
    linarith
  have hslack_aux (N : Multiset (Finset V))
      (hN : ∀ S ∈ N, S.Nonempty ∧ S ≠ univ) :
      rho * ((N.filter large).card : ℝ) ≤ (N.map (slack x)).sum := by
    induction N using Multiset.induction_on with
    | empty => simp
    | @cons S N ih =>
      have hS := hN S (by simp)
      have hN' : ∀ A ∈ N, A.Nonempty ∧ A ≠ univ := by
        intro A hA
        exact hN A (by simp [hA])
      have hi := ih hN'
      by_cases hs : large S
      · simp only [Multiset.filter_cons, hs, if_true, Multiset.card_add,
          Multiset.card_singleton, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
          Nat.cast_one]
        have hS' := hlower S hs
        linarith
      · simp only [Multiset.filter_cons, hs, if_false, zero_add, Multiset.map_cons,
          Multiset.sum_cons]
        linarith [hslack_nonneg S hS]
  have hslack := hslack_aux M hm
  have hsplit_aux (N : Multiset (Finset V)) :
      (N.map fun S => cutWeight x S).sum =
        2 * (N.card : ℝ) + 2 * (N.map (slack x)).sum := by
    induction N using Multiset.induction_on with
    | empty => simp
    | @cons S M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      unfold slack at *
      linarith
  have hsplit := hsplit_aux M
  have htree := tree_floor hx hk M he
  have hobjective :
      objective (treePrice M k) x < ((M.card ⌈/⌉ k : ℕ) : ℝ) :=
    lt_of_not_ge hfail
  have hsum :
      (M.map fun S => cutWeight x S).sum <
        2 * (k : ℝ) * ((M.card ⌈/⌉ k : ℕ) : ℝ) :=
    lt_of_le_of_lt htree (mul_lt_mul_of_pos_left hobjective (by positivity))
  have hcard : M.card ≤ k * (M.card ⌈/⌉ k) :=
    (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hcast :
      ((k * (M.card ⌈/⌉ k) - M.card : ℕ) : ℝ) =
        (k : ℝ) * ((M.card ⌈/⌉ k : ℕ) : ℝ) - (M.card : ℝ) := by
    rw [Nat.cast_sub hcard, Nat.cast_mul]
  have hfirst :
      rho * ((M.filter large).card : ℝ) <
        ((k * (M.card ⌈/⌉ k) - M.card : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  have hgap : k * (M.card ⌈/⌉ k) - M.card < k := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hdiv := Nat.mul_div_le (M.card + k - 1) k
    omega
  have hk_one : 1 ≤ k := hk
  have hgap_le : k * (M.card ⌈/⌉ k) - M.card ≤ k - 1 := by omega
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_one]
    norm_num
  have hsecond : rho * ((M.filter large).card : ℝ) < (k : ℝ) - 1 := by
    rw [← hk_cast]
    exact hfirst.trans_le (by exact_mod_cast hgap_le)
  exact ⟨hfirst, hsecond⟩

/-- A violated tree inequality for triple weights has less than 3(k - 1) large splits. -/
theorem triple_short_tree {U : V → V → V → ℝ} (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b))
    (hfail : ¬ ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (treePrice M k) (used U)) :
    (M.filter large).card < 3 * (k - 1) := by
  classical
  have h := (short_tree hu.feasible (fun S hS => hu.cut_slack S hS)
    hk M hm he hfail).2
  have hk_one : 1 ≤ k := hk
  have hr : ((M.filter large).card : ℝ) < 3 * ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_one]
    norm_num at h ⊢
    linarith
  exact_mod_cast hr

#print axioms short_tree
#print axioms triple_short_tree

end

end HalfCuts
