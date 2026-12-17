import BlockCertificate
import BlockPrice
import BlockSizes
import BlockSigns
import LinePerimeter

/-!
# A line distance and disjoint path blocks

The block weight is a lower bound on the height difference
between different pieces of that block. Heights of different blocks can
coincide. Vertices with no block are permitted.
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
def pathRest (B : I → Finset (Finset V)) (w : I → ℝ) (z : V → ℝ) (a b : V) : ℝ :=
  |z a - z b| - ∑ i, if apart (B i) a b then w i else 0

variable {B : I → Finset (Finset V)} {w : I → ℝ} {z : V → ℝ}

omit [Fintype V] in
private theorem rest_eq (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (w : I → ℝ) (z : V → ℝ) (i : I) (a b : V) (ha : a ∈ covered (B i) ∨ b ∈ covered (B i)) :
    pathRest B w z a b = lineRest (B i) (w i) z a b := by
  unfold pathRest lineRest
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
    (hz : ∀ i a b, apart (B i) a b → w i ≤ |z a - z b|) (a b : V) :
    0 ≤ pathRest B w z a b := by
  by_cases he : ∃ i, apart (B i) a b
  · obtain ⟨i,hi⟩ := he
    rw [rest_eq hd _ _ i a b (.inl hi.1),lineRest,if_pos hi]
    exact sub_nonneg.mpr (hz i a b hi)
  push_neg at he
  simp [pathRest,he]

private theorem path_decompose (hs : ∀ i, Separated (B i)) (w : I → ℝ)
    (z : V → ℝ) (a b : V) :
    pathPrice B w z a b =
      pathRest B w z a b + (∑ i, blockPrice (B i) (w i) (w i) a b)/2 := by
  have he (i : I) : blockPrice (B i) (w i) (w i) a b =
      2 * (w i * delta (covered (B i)) a b + if apart (B i) a b then w i else 0) := by
    rw [blockPrice_formula (hs i)]
    split <;> ring
  simp only [pathPrice,pathRest,he,← mul_sum,sum_add_distrib]
  ring

private theorem path_perimeter (hs : ∀ i, Separated (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i a b, apart (B i) a b → w i ≤ |z a - z b|) (v a b : V) :
    (∑ i, blockTurn (B i) (w i) (w i) v a b) ≤
      pathRest B w z v a + pathRest B w z v b + pathRest B w z a b := by
  have h0 := add_nonneg (add_nonneg (rest_nonneg hd hz v a)
    (rest_nonneg hd hz v b)) (rest_nonneg hd hz a b)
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
      exact line_perimeter _ _ _ (hz i) v a b hi hrep
    · intro j _ hji
      exact hminor j (fun hj => disjoint_majority (hd j i hji) hj hi)
    · simp
  · rw [sum_eq_zero fun j _ => hminor j (fun hj => hm ⟨j,hj⟩)]
    exact h0

/-- One family of oriented cuts gives the path bound at all heights. -/
theorem line_certificate [Nontrivial I] (hs : ∀ i, Separated (B i))
    (hn : ∀ i, 2 ≤ (B i).card) (hb : ∀ i, ∀ A ∈ B i, A.Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j)))
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i a b, apart (B i) a b → w i ≤ |z a - z b|) :
    ∃ (S : (Σ i : I, Option ↥(B i)) → Finset V) (p : (Σ i : I, Option ↥(B i)) → ℝ),
      OrientedBound S p (pathRest B w z) (pathPrice B w z) ∧
      (∑ j, p j) = ∑ i, (w i + (B i).card * w i) := by
  obtain ⟨ht,hc,_⟩ := block_sizes B hs hn hb hd
  exact block_certificate B w w _ _ ht hc hw hw (rest_nonneg hd hz)
    (path_decompose hs w z) (fun v a b _ => path_perimeter hs hd hw hz v a b)

#print axioms line_certificate
end
end FractionalCuts
