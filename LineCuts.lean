import BlockCertificate
import BlockPrice
import BlockSizes
import BlockSigns
import LinePerimeter
import MetricCliqueTrees

/-!
# Oriented bounds for disjoint blocks in a metric

A line and a set of disjoint handle cuts each give a metric
with the required perimeter bound. A vertex can have no block.
-/

namespace FractionalCuts
open Finset CutObjectives
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Height distance plus the cost for a change of block. -/
def pathPrice (B : I → Finset (Finset V)) (w : I → ℝ) (z : V → ℝ) (a b : V) : ℝ :=
  |z a - z b| + ∑ i, w i * delta (covered (B i)) a b

/-- Remove one step for each pair of different pieces in the same block. -/
def blockResidual (B : I → Finset (Finset V)) (w : I → ℝ) (d : V → V → ℝ) (a b : V) : ℝ :=
  d a b - ∑ i, if apart (B i) a b then w i else 0

variable {B : I → Finset (Finset V)} {w : I → ℝ} {d : V → V → ℝ}

omit [Fintype V] in
private theorem rest_eq (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (w : I → ℝ) (d : V → V → ℝ) (i : I) (a b : V) (ha : a ∈ covered (B i) ∨ b ∈ covered (B i)) :
    blockResidual B w d a b = localRest (B i) (w i) d a b := by
  unfold blockResidual localRest
  rw [sum_eq_single i]
  · intro j _ hji
    have hn : ¬ apart (B j) a b := by
      intro h
      cases ha with
      | inl h' => exact disjoint_left.mp (hd j i hji) h.1 h'
      | inr h' => exact disjoint_left.mp (hd j i hji) h.2.1 h'
    exact if_neg hn
  · simp

omit [Fintype V] in
private theorem rest_nonneg (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (h0 : ∀ a b, 0 ≤ d a b) (hz : ∀ i a b, apart (B i) a b → w i ≤ d a b) (a b : V) :
    0 ≤ blockResidual B w d a b := by
  by_cases he : ∃ i, apart (B i) a b
  · obtain ⟨i,hi⟩ := he
    rw [rest_eq hd _ _ i a b (.inl hi.1),localRest,if_pos hi]
    exact sub_nonneg.mpr (hz i a b hi)
  push_neg at he
  simpa [blockResidual,he] using h0 a b

private theorem path_decompose (hs : ∀ i, Separated (B i)) (w : I → ℝ)
    (d : V → V → ℝ) (a b : V) :
    d a b + (∑ i, w i * delta (covered (B i)) a b) =
      blockResidual B w d a b + (∑ i, blockPrice (B i) (w i) (w i) a b)/2 := by
  have he (i : I) : blockPrice (B i) (w i) (w i) a b =
      2 * (w i * delta (covered (B i)) a b + if apart (B i) a b then w i else 0) := by
    rw [blockPrice_formula (hs i)]
    split <;> ring
  simp only [blockResidual,he,← mul_sum,sum_add_distrib]
  ring

private theorem path_perimeter (hs : ∀ i, Separated (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (hsymm : ∀ a b, d a b = d b a) (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hf : ∀ i v a b, w i ≤ d v a → w i ≤ d v b → w i ≤ d a b →
      4*w i ≤ d v a + d v b + d a b)
    (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i a b, apart (B i) a b → w i ≤ d a b) (v a b : V) :
    (∑ i, blockTurn (B i) (w i) (w i) v a b) ≤
      blockResidual B w d v a + blockResidual B w d v b + blockResidual B w d a b := by
  have h0 := add_nonneg (add_nonneg (rest_nonneg hd (cost_nonneg hsymm ht) hz v a)
    (rest_nonneg hd (cost_nonneg hsymm ht) hz v b)) (rest_nonneg hd (cost_nonneg hsymm ht) hz a b)
  have hminor (j : I) (hj : ¬ majority (B j) v a b) :
      blockTurn (B j) (w j) (w j) v a b = 0 := by
    simp [blockTurn_minor (hs j) _ _ v a b hj]
  by_cases hm : ∃ i, majority (B i) v a b
  · obtain ⟨i,hi⟩ := hm
    rw [sum_eq_single i]
    · by_cases hrep : repeatsPiece (B i) v a b
      · exact (blockTurn_repeat (hs i) (hw i) le_rfl v a b hrep).trans h0
      refine (blockTurn_le (hs i) (hw i) le_rfl v a b).trans ?_
      have hv := hi
      unfold majority at hv
      rw [rest_eq hd _ _ i v a (by tauto), rest_eq hd _ _ i v b (by tauto),
        rest_eq hd _ _ i a b (by tauto)]
      exact block_perimeter _ _ _ hsymm ht (hz i) (hf i) v a b hi hrep
    · intro j _ hji
      exact hminor j (fun hj => disjoint_majority (hd j i hji) hj hi)
    · simp
  · rw [sum_eq_zero fun j _ => hminor j (fun hj => hm ⟨j,hj⟩)]
    exact h0

/-- A block certificate for a metric with the three-point bound. -/
theorem distance_certificate [Nontrivial I] (hs : ∀ i, Separated (B i))
    (hn : ∀ i, 2 ≤ (B i).card) (hb : ∀ i, ∀ A ∈ B i, A.Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (hsymm : ∀ a b, d a b = d b a) (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hf : ∀ i v a b, w i ≤ d v a → w i ≤ d v b → w i ≤ d a b →
      4*w i ≤ d v a + d v b + d a b)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i a b, apart (B i) a b → w i ≤ d a b) :
    ∃ (S : (Σ i : I, Option ↥(B i)) → Finset V) (p : (Σ i : I, Option ↥(B i)) → ℝ),
      OrientedBound S p (blockResidual B w d) (fun a b => d a b + ∑ i, w i * delta (covered (B i)) a b) ∧
      (∑ j, p j) = ∑ i, (w i + (B i).card * w i) := by
  obtain ⟨hsz,hc,_⟩ := block_sizes B hs hn hb hd
  exact block_certificate B w w _ _ hsz hc hw hw (rest_nonneg hd (cost_nonneg hsymm ht) hz)
    (path_decompose hs w d) (fun v a b _ => path_perimeter hs hd hsymm ht hf hw hz v a b)

#print axioms distance_certificate
end
end FractionalCuts
