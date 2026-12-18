import RankOneBackward
import SplitUncross

/-!
# Subtour bounds for trees with integer edge lengths

Each split gives a minimum of one unit before division.
The ceiling of a half distance divided by k gives a price.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

def treePrice (M : Multiset (Finset V)) (k : ℕ) (a b : V) : ℝ :=
  ((halfDist M a b ⌈/⌉ k : ℕ) : ℝ)

theorem split_value (hx : SubtourFeasible x) (M : Multiset (Finset V)) :
    objective (fun a b => (lengthSum M a b : ℝ)) x =
      (M.map fun S => cutWeight x S).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [lengthSum,objective]
  | @cons S M ih =>
    simp only [lengthSum_cons,Nat.cast_add,cast_across,Multiset.map_cons,Multiset.sum_cons]
    rw [objective_add,objective_delta hx.symm,ih]

theorem split_floor (hx : SubtourFeasible x) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) :
    2 * (M.card : ℝ) ≤ (M.map fun S => cutWeight x S).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons S M ih =>
    have hs := hm S (by simp)
    have hh := ih (fun A ha => hm A (by simp [ha]))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith [hx.subtour S hs.1 hs.2]

theorem tree_floor (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (M : Multiset (Finset V)) (he : ∀ a b, Even (lengthSum M a b)) :
    (M.map fun S => cutWeight x S).sum ≤ 2 * (k : ℝ) * objective (treePrice M k) x := by
  rw [← split_value hx,← objective_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right ?_ (hx.nonneg a b)) (by norm_num)
  have hu := (ceilDiv_le_iff_le_mul hk).mp (le_refl (halfDist M a b ⌈/⌉ k))
  have hh : lengthSum M a b = 2 * halfDist M a b := by
    have h := Nat.even_iff.mp (he a b)
    unfold halfDist
    omega
  change (lengthSum M a b : ℝ) ≤ 2 * (k : ℝ) * treePrice M k a b
  unfold treePrice
  rw [mul_assoc,hh]
  exact_mod_cast Nat.mul_le_mul_left 2 hu

theorem tree_uncross (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (r : V) (L : Multiset (Finset V)) (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b)) :
    ∃ K : Multiset (Finset V), K.card = L.card ∧
      (∀ S ∈ K, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum K a b)) ∧ objective (treePrice K k) x ≤ objective (treePrice L k) x := by
  obtain ⟨M,hm,hM,heq⟩ := orient_splits r L hl
  obtain ⟨K,hk',hn,hc,_,hp',hle⟩ := uncross r M hM
  have he' (a b : V) : Even (lengthSum K a b) := by
    rw [Nat.even_iff,hp',heq]
    exact Nat.even_iff.mp (he a b)
  refine ⟨K,hk'.trans hm,hn,hc,he',?_⟩
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right ?_ (hx.nonneg a b)) (by norm_num)
  unfold treePrice
  norm_cast
  rw [ceilDiv_le_iff_le_mul hk]
  apply le_trans _ ((ceilDiv_le_iff_le_mul hk).mp le_rfl)
  unfold halfDist
  rw [← heq]
  exact Nat.div_le_div_right (hle a b)

#print axioms tree_floor
#print axioms tree_uncross
end
end HalfCuts
