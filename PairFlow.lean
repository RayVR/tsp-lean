import PairCycle

namespace PairFlow

open PairCycle SelectedCutTours

variable {I : Type*}

/-- The flow that leaves one orientation on a directed column link. -/
def rowMass (y : I → I → Bool → Bool → ℝ) (i j : I) (b : Bool) : ℝ :=
  ∑ b', y i j b b'

/-- The flow that enters one orientation on a directed column link. -/
def columnMass (y : I → I → Bool → Bool → ℝ) (i j : I) (b' : Bool) : ℝ :=
  ∑ b, y i j b b'

/-- The weighted cost of an open transition to the next column. -/
def transitionCost (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (i j : I) : ℝ :=
  ∑ b, ∑ b', y i j b b' *
    (c (i, !b) (j, b') + c (j, b') (j, !b'))

/-- The weighted cost of the closing link to the root column. -/
def closingCost (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (i r : I) : ℝ :=
  ∑ b, ∑ b', y i r b b' * c (i, !b) (r, b')

/-- The flow cost on the directed links of `arcs i tail root`. -/
def flowCost (c : (I × Bool) → (I × Bool) → ℝ) (root : I)
    (y : I → I → Bool → Bool → ℝ) : I → List I → ℝ
  | i, [] => closingCost c y i root
  | i, j :: tail => transitionCost c y i j + flowCost c root y j tail

private theorem dpStep_pointwise_le (c : (I × Bool) → (I × Bool) → ℝ)
    (i j : I) (st : ℝ × ℝ) (b b' : Bool) :
    pickState (dpStep c i j st) b' ≤
      pickState st b + c (i, !b) (j, b') + c (j, b') (j, !b') := by
  cases b <;> cases b' <;>
    simp only [pickState, dpStep, Bool.not_false, Bool.not_true]
  · exact add_le_add_right (min_le_left _ _) _
  · exact add_le_add_right (min_le_left _ _) _
  · exact add_le_add_right (min_le_right _ _) _
  · exact add_le_add_right (min_le_right _ _) _

private theorem dpStep_weighted_le (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (i j : I) (st : ℝ × ℝ)
    (hy : ∀ b b', 0 ≤ y i j b b') :
    ∑ b', columnMass y i j b' * pickState (dpStep c i j st) b' ≤
      (∑ b, rowMass y i j b * pickState st b) + transitionCost c y i j := by
  have hp (b b' : Bool) := mul_le_mul_of_nonneg_left
    (dpStep_pointwise_le c i j st b b') (hy b b')
  simp only [columnMass, rowMass, transitionCost]
  simp_rw [Finset.sum_mul]
  calc
    ∑ b', ∑ b, y i j b b' * pickState (dpStep c i j st) b'
        ≤ ∑ b', ∑ b, y i j b b' *
            (pickState st b + c (i, !b) (j, b') + c (j, b') (j, !b')) := by
          exact Finset.sum_le_sum fun b' _ => Finset.sum_le_sum fun b _ => hp b b'
    _ = (∑ b, ∑ b', y i j b b' * pickState st b) +
          ∑ b, ∑ b', y i j b b' *
            (c (i, !b) (j, b') + c (j, b') (j, !b')) := by
          rw [Finset.sum_comm]
          simp_rw [mul_add]
          simp_rw [Finset.sum_add_distrib]
          ring

private theorem dpFold_flow_le (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (root prev i : I) (st : ℝ × ℝ)
    (tail : List I) (G : List (I × I))
    (hy : ∀ i j b b', 0 ≤ y i j b b')
    (hbal : ∀ i j k, (i, j) ∈ G → (j, k) ∈ G →
      ∀ b, columnMass y i j b = rowMass y j k b)
    (hin : (prev, i) ∈ G)
    (hsub : ∀ e, e ∈ arcs i tail root → e ∈ G) :
    let res := dpFold c i st tail
    (∑ b, columnMass y prev i b * pickState st b) +
        (flowCost c root y i tail - closingCost c y res.1 root) ≥
      ∑ b, rowMass y res.1 root b * pickState res.2 b := by
  induction tail generalizing prev i st with
  | nil =>
      have hout : (i, root) ∈ G := hsub (i, root) (by simp)
      have hb := hbal prev i root hin hout
      simp only [dpFold, List.foldl_nil, flowCost, ge_iff_le, sub_self, add_zero]
      exact le_of_eq (Finset.sum_congr rfl fun b _ => congrArg (fun x => x * pickState st b) (hb b).symm)
  | cons j tail ih =>
      have hij : (i, j) ∈ G := hsub (i, j) (by simp)
      have htail : ∀ e, e ∈ arcs j tail root → e ∈ G := by
        intro e he
        exact hsub e (by simp [he])
      have hrec := ih i j (dpStep c i j st) hij htail
      have hstep := dpStep_weighted_le c y i j st (hy i j)
      have hmatch :
          ∑ b, columnMass y prev i b * pickState st b =
            ∑ b, rowMass y i j b * pickState st b := by
        exact Finset.sum_congr rfl fun b _ => congrArg (fun x => x * pickState st b)
          (hbal prev i j hin hij b)
      simp only [dpFold, List.foldl_cons, flowCost] at hrec ⊢
      rw [hmatch]
      calc
        ∑ b, rowMass y i j b * pickState st b +
              (transitionCost c y i j + flowCost c root y j tail -
                closingCost c y (dpFold c j (dpStep c i j st) tail).1 root)
            = (∑ b, rowMass y i j b * pickState st b + transitionCost c y i j) +
                (flowCost c root y j tail -
                  closingCost c y (dpFold c j (dpStep c i j st) tail).1 root) := by ring
        _ ≥ (∑ b, columnMass y i j b * pickState (dpStep c i j st) b) +
                (flowCost c root y j tail -
                  closingCost c y (dpFold c j (dpStep c i j st) tail).1 root) :=
              add_le_add_right hstep _
        _ ≥ ∑ b, rowMass y (dpFold c j (dpStep c i j st) tail).1 root b *
              pickState (dpFold c j (dpStep c i j st) tail).2 b := hrec

private theorem fixedStart_close_le (c : (I × Bool) → (I × Bool) → ℝ)
    (r : I) (j : I) (tail : List I) (b₀ : Bool) :
    let base := c (r, b₀) (r, !b₀)
    let st :=
      (base + c (r, !b₀) (j, false) + c (j, false) (j, true),
       base + c (r, !b₀) (j, true) + c (j, true) (j, false))
    let res := dpFold c j st tail
    ∀ b, dpFixedStart c r (j :: tail) b₀ ≤
      pickState res.2 b + c (res.1, !b) (r, b₀) := by
  dsimp only
  intro b
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem rowMass_fixed (y : I → I → Bool → Bool → ℝ) (i j : I)
    (q : ℝ) (b₀ : Bool) (htotal : ∑ b, ∑ b', y i j b b' = q)
    (hfix : ∀ b, b ≠ b₀ → ∀ b', y i j b b' = 0) :
    ∀ b, rowMass y i j b = if b = b₀ then q else 0 := by
  intro b
  cases b₀ <;> cases b <;>
    simp only [Fintype.sum_bool, rowMass, if_pos, if_false, Bool.false_eq_true,
      Bool.true_eq_false] at htotal ⊢
  · have h₁ := hfix true (by decide) false
    have h₂ := hfix true (by decide) true
    linarith
  · rw [hfix true (by decide) false, hfix true (by decide) true]
    ring
  · rw [hfix false (by decide) false, hfix false (by decide) true]
    ring
  · have h₁ := hfix false (by decide) false
    have h₂ := hfix false (by decide) true
    linarith

private theorem entry_eq_zero_of_columnMass_eq_zero
    (y : I → I → Bool → Bool → ℝ) (i j : I)
    (hy : ∀ b b', 0 ≤ y i j b b') {b' : Bool}
    (hz : columnMass y i j b' = 0) (b : Bool) : y i j b b' = 0 := by
  cases b <;> simp only [columnMass, Fintype.sum_bool] at hz ⊢
  · nlinarith [hy false b', hy true b']
  · nlinarith [hy false b', hy true b']

private theorem initial_flow_eq (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (r j : I) (q : ℝ) (b₀ : Bool)
    (htotal : ∑ b, ∑ b', y r j b b' = q)
    (hfix : ∀ b, b ≠ b₀ → ∀ b', y r j b b' = 0) :
    let base := c (r, b₀) (r, !b₀)
    let st :=
      (base + c (r, !b₀) (j, false) + c (j, false) (j, true),
       base + c (r, !b₀) (j, true) + c (j, true) (j, false))
    ∑ b, columnMass y r j b * pickState st b =
      q * base + transitionCost c y r j := by
  dsimp only
  cases b₀ <;>
    simp only [columnMass, rowMass, transitionCost, pickState, Fintype.sum_bool,
      Bool.not_false, Bool.not_true] at htotal ⊢
  · have h₁ := hfix true (by decide) false
    have h₂ := hfix true (by decide) true
    rw [h₁, h₂] at htotal ⊢
    rw [← htotal]
    ring
  · have h₁ := hfix false (by decide) false
    have h₂ := hfix false (by decide) true
    rw [h₁, h₂] at htotal ⊢
    rw [← htotal]
    ring

private theorem close_flow_eq (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (i r : I) (q : ℝ) (b₀ : Bool) (st : ℝ × ℝ)
    (hy : ∀ b b', 0 ≤ y i r b b')
    (hcol : ∀ b, columnMass y i r b = if b = b₀ then q else 0) :
    ∑ b, rowMass y i r b *
        (pickState st b + c (i, !b) (r, b₀)) =
      (∑ b, rowMass y i r b * pickState st b) + closingCost c y i r := by
  cases b₀
  · have hc := hcol true
    simp at hc
    have hft := entry_eq_zero_of_columnMass_eq_zero y i r hy hc false
    have htt := entry_eq_zero_of_columnMass_eq_zero y i r hy hc true
    simp only [rowMass, columnMass, closingCost, pickState, Fintype.sum_bool,
      Bool.not_false, Bool.not_true, hft, htt]
    ring
  · have hc := hcol false
    simp at hc
    have hff := entry_eq_zero_of_columnMass_eq_zero y i r hy hc false
    have htf := entry_eq_zero_of_columnMass_eq_zero y i r hy hc true
    simp only [rowMass, columnMass, closingCost, pickState, Fintype.sum_bool,
      Bool.not_false, Bool.not_true, hff, htf]
    ring

private theorem total_nonneg (y : I → I → Bool → Bool → ℝ) (i j : I) (q : ℝ)
    (hy : ∀ b b', 0 ≤ y i j b b') (htotal : ∑ b, ∑ b', y i j b b' = q) :
    0 ≤ q := by
  rw [← htotal]
  exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun b' _ => hy b b'

private theorem rowMass_nonneg (y : I → I → Bool → Bool → ℝ) (i j : I)
    (hy : ∀ b b', 0 ≤ y i j b b') (b : Bool) : 0 ≤ rowMass y i j b :=
  Finset.sum_nonneg fun b' _ => hy b b'

private theorem dpFold_closing_mem (c : (I × Bool) → (I × Bool) → ℝ)
    (root i : I) (st : ℝ × ℝ) (tail : List I) :
    ((dpFold c i st tail).1, root) ∈ arcs i tail root := by
  induction tail generalizing i st with
  | nil => simp [dpFold]
  | cons j tail ih =>
      simp only [dpFold, List.foldl_cons, arcs_cons, List.mem_cons]
      exact Or.inr (ih j (dpStep c i j st))

private theorem closingCost_fixed (c : (I × Bool) → (I × Bool) → ℝ)
    (y : I → I → Bool → Bool → ℝ) (i r : I) (q : ℝ) (b₀ : Bool)
    (hy : ∀ b b', 0 ≤ y i r b b')
    (hrow : ∀ b, rowMass y i r b = if b = b₀ then q else 0)
    (hcol : ∀ b, columnMass y i r b = if b = b₀ then q else 0) :
    closingCost c y i r = q * c (i, !b₀) (r, b₀) := by
  have heq := close_flow_eq c y i r q b₀ (0, 0) hy hcol
  cases b₀ <;>
    simp only [pickState, zero_add, Fintype.sum_bool, hrow, if_pos, if_false,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      zero_mul, add_zero] at heq ⊢ <;>
    linarith

/-- A conserved two-state link flow bounds the exact Q-node cycle cost.
The source orientation at the root is fixed to `b₀`. -/
theorem dpMinCost_mul_le_flow (c : (I × Bool) → (I × Bool) → ℝ)
    (r : I) (l : List I) (y : I → I → Bool → Bool → ℝ) (q : ℝ) (b₀ : Bool)
    (hy : ∀ i j b b', 0 ≤ y i j b b')
    (htotal : ∀ i j, (i, j) ∈ arcs r l r → ∑ b, ∑ b', y i j b b' = q)
    (hbal : ∀ i j k, (i, j) ∈ arcs r l r → (j, k) ∈ arcs r l r →
      ∀ b, columnMass y i j b = rowMass y j k b)
    (hstart : ∀ j, (r, j) ∈ arcs r l r → ∀ b, b ≠ b₀ → ∀ b', y r j b b' = 0) :
    q * dpMinCost c r l ≤
      q * c (r, b₀) (r, !b₀) + flowCost c r y r l := by
  cases l with
  | nil =>
      have hmem : (r, r) ∈ arcs r [] r := by simp
      have ht := htotal r r hmem
      have hf := hstart r hmem
      have hr := rowMass_fixed y r r q b₀ ht hf
      have hc : ∀ b, columnMass y r r b = if b = b₀ then q else 0 := by
        intro b
        rw [hbal r r r hmem hmem b, hr]
      have hq := total_nonneg y r r q (hy r r) ht
      have hcost := closingCost_fixed c y r r q b₀ (hy r r) hr hc
      have hfixed : dpMinCost c r [] ≤ dpFixedStart c r [] b₀ := by
        cases b₀
        · exact min_le_left _ _
        · exact min_le_right _ _
      calc
        q * dpMinCost c r [] ≤ q * dpFixedStart c r [] b₀ :=
          mul_le_mul_of_nonneg_left hfixed hq
        _ = q * c (r, b₀) (r, !b₀) + flowCost c r y r [] := by
          simp only [dpFixedStart, flowCost]
          rw [hcost]
          ring
  | cons j tail =>
      let G := arcs r (j :: tail) r
      let base := c (r, b₀) (r, !b₀)
      let st : ℝ × ℝ :=
        (base + c (r, !b₀) (j, false) + c (j, false) (j, true),
         base + c (r, !b₀) (j, true) + c (j, true) (j, false))
      let res := dpFold c j st tail
      have hopen : (r, j) ∈ G := by simp [G]
      have hopenTotal := htotal r j (by simp)
      have hfix := hstart j (by simp)
      have hrowOpen := rowMass_fixed y r j q b₀ hopenTotal hfix
      have hq := total_nonneg y r j q (hy r j) hopenTotal
      have hsub : ∀ e, e ∈ arcs j tail r → e ∈ G := by
        intro e he
        simp [G, he]
      have hfold := dpFold_flow_le c y r r j st tail G hy
        (fun i j k hij hjk => hbal i j k (by simpa [G] using hij) (by simpa [G] using hjk))
        hopen hsub
      have hcloseMem : (res.1, r) ∈ G := by
        exact hsub (res.1, r) (by simpa [res] using dpFold_closing_mem c r j st tail)
      have hcloseTotal := htotal res.1 r (by simpa [G] using hcloseMem)
      have hcolClose : ∀ b, columnMass y res.1 r b = if b = b₀ then q else 0 := by
        intro b
        rw [hbal res.1 r j (by simpa [G] using hcloseMem)
          (by simp [G]) b, hrowOpen]
      have hsumClose : ∑ b, rowMass y res.1 r b = q := by
        simpa only [rowMass] using hcloseTotal
      have hclosePoint := fixedStart_close_le c r j tail b₀
      have hcloseWeighted :
          q * dpFixedStart c r (j :: tail) b₀ ≤
            (∑ b, rowMass y res.1 r b * pickState res.2 b) +
              closingCost c y res.1 r := by
        calc
          q * dpFixedStart c r (j :: tail) b₀ =
              ∑ b, rowMass y res.1 r b * dpFixedStart c r (j :: tail) b₀ := by
                rw [← hsumClose, Finset.sum_mul]
          _ ≤ ∑ b, rowMass y res.1 r b *
                (pickState res.2 b + c (res.1, !b) (r, b₀)) := by
              exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (by simpa [base, st, res] using hclosePoint b)
                (rowMass_nonneg y res.1 r (hy res.1 r) b)
          _ = (∑ b, rowMass y res.1 r b * pickState res.2 b) +
                closingCost c y res.1 r :=
              close_flow_eq c y res.1 r q b₀ res.2 (hy res.1 r) hcolClose
      have hinit := initial_flow_eq c y r j q b₀ hopenTotal hfix
      have hfixed : dpMinCost c r (j :: tail) ≤ dpFixedStart c r (j :: tail) b₀ := by
        cases b₀
        · exact min_le_left _ _
        · exact min_le_right _ _
      calc
        q * dpMinCost c r (j :: tail) ≤ q * dpFixedStart c r (j :: tail) b₀ :=
          mul_le_mul_of_nonneg_left hfixed hq
        _ ≤ (∑ b, rowMass y res.1 r b * pickState res.2 b) +
              closingCost c y res.1 r := hcloseWeighted
        _ ≤ ((∑ b, columnMass y r j b * pickState st b) +
              (flowCost c r y j tail - closingCost c y res.1 r)) +
              closingCost c y res.1 r := add_le_add_right hfold _
        _ = q * c (r, b₀) (r, !b₀) + flowCost c r y r (j :: tail) := by
          rw [hinit]
          simp only [base, flowCost]
          ring

#print axioms dpMinCost_mul_le_flow

end PairFlow
