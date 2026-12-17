import ArmPrice
import ArmBudget
import TripleAverage
import TreeLeaves

/-!
# A residue bound on leaf lengths

For each leaf, measure the distance of its length to a multiple of k.
A triangle bounds three such distances by its price errors and its
internal length. The cut bound of 8/3 pays for the internal length.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

private theorem internal_mass (hu : TripleWeights U) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, large S) :
    8 * (M.card : ℝ) ≤ 3 * objective (fun a b => (lengthSum M a b : ℝ)) (used U) := by
  rw [split_value hu.feasible]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    have hs := hu.cut_slack S (hm S (by simp))
    unfold slack at hs
    have ht := ih fun T hT => hm T (by simp [hT])
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem residue_bound (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S) (he : ∀ a b, Even (lengthSum M a b)) :
    (∑ a, (residue k (M.count (leaf r a)) : ℝ)) + 4 * M.card ≤
      (4 * k) * objective (treePrice M k) (used U) := by
  classical
  let L := M.filter large
  let D := lengthSum L
  let q := fun a => M.count (leaf r a)
  let A := fun a b => (4 : ℝ) * ((armError k q D a b + D a b : ℕ) : ℝ) +
    (-3) * (D a b : ℝ)
  have hl (a b : V) (hab : a ≠ b) : lengthSum M a b = D a b + q a + q b :=
    leaf_lengths hn r M hm a b hab
  have hp (a b : V) : Even (D a b + q a + q b) := by
    by_cases hab : a = b
    · subst b
      simp [D,lengthSum,across]
    rw [← hl a b hab]
    exact he _ _
  have ha := hu.triple_average (fun a => residue k (q a)) A (by
    intro a b c hab hac hbc
    have h := triple_residue hk q D (length_symm L)
      (fun t => by simp [D,lengthSum,across]) (lengthSum_triangle L)
      (fun i j _ => hp i j) hab hac hbc
    dsimp only [A]
    push_cast
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at h'
    linarith only [h'])
  have hv : objective A (used U) = (8 * k) * objective (treePrice M k) (used U) +
      (-3) * objective (fun a b => (D a b : ℝ)) (used U) +
      (-4) * (2 * ∑ a, (q a : ℝ)) := by
    unfold A
    rw [objective_add,objective_mul,objective_mul,arm_payment hu.feasible hk q D hp,
      tree_arms hu.feasible M k q D hl]
    ring
  have hd : 8 * (L.card : ℝ) ≤ 3 * objective (fun a b => (D a b : ℝ)) (used U) :=
    internal_mass hu L (fun _ hs => (Multiset.mem_filter.mp hs).2)
  have hc : (M.card : ℝ) = (L.card : ℝ) + ∑ a, (q a : ℝ) := by
    rw [leaf_count hn r M hm,Nat.cast_add,Nat.cast_sum]
  change (∑ a, (residue k (q a) : ℝ)) + _ ≤ _
  rw [hv] at ha
  linarith

#print axioms residue_bound
end
end HalfCuts
