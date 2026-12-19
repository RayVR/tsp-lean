import CutParityObstruction
import CutParityTriangle

/-!
# Two-link cycle samples

The samples extend each corner law across two consecutive children.
The internal column has one or two copies. Each internal edge has mean use at most two thirds.
-/

namespace CutParityLaw.Cycle

open Finset

noncomputable section

/-- Six equally weighted copies realize each corner law. -/
def root (k : Fin 3) (r : Fin 6) : Pattern :=
  if k = 0 then
    ![(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)] r
  else if k = 1 then
    ![(1, false), (1, false), (1, true), (1, true), (3, false), (3, true)] r
  else
    ![(0, false), (0, false), (0, true), (0, true), (3, false), (3, true)] r

/-- The parity of the two edges in one column. -/
def oddColumn (p : Pattern) : Bool := decide (p.1 = 0 ∨ p.1 = 1)

/-- The two top bits and the column parity give all four bits of a child. -/
def intervalPattern (odd left right : Bool) : Pattern :=
  if odd then
    if left then if right then (2, false) else (0, false)
    else if right then (0, true) else (2, true)
  else
    if left then if right then (3, true) else (1, false)
    else if right then (1, true) else (3, false)

theorem intervalPattern_bits (odd left right : Bool) :
    (∀ i, parity (intervalPattern odd left right) i =
      ![left, right, left ^^ odd, right ^^ odd] i) := by
  intro i
  cases odd <;> cases left <;> cases right <;> fin_cases i <;>
    decide

/-- An odd column has one edge. An even column has two single edges or one double edge.
-/
def edgeUse (odd top selected edge : Bool) : ℕ :=
  if odd then if top = edge then 1 else 0
  else if top then 1 else if selected = edge then 2 else 0

theorem edgeUse_total_positive (odd top selected : Bool) :
    0 < edgeUse odd top selected false + edgeUse odd top selected true := by
  cases odd <;> cases top <;> cases selected <;> decide

theorem edgeUse_selected_sum (odd top edge : Bool) :
    ∑ selected : Bool, edgeUse odd top selected edge =
      if odd then if top = edge then 2 else 0 else 2 := by
  cases odd <;> cases top <;> cases edge <;> decide

abbrev PairSample := Fin 6 × Bool × Bool

/-- Uniform weight for the two-child samples. -/
def pairWeight (_k : Fin 3) (_x : PairSample) : ℝ := 1 / 24

def pairParent (k : Fin 3) (x : PairSample) : Pattern := root k x.1

/-- The two flips have the required endpoint parity. -/
def pairFlip (k : Fin 3) (x : PairSample) (i : Fin 2) : Bool :=
  let p := pairParent k x
  let left := parity p 0
  let right := parity p 2
  if left ≠ right then
    if x.2.1 then decide (i = 1) else decide (i = 0)
  else if k = 1 ∧ p.1 = 1 then x.2.1
  else true

def pairTop (k : Fin 3) (x : PairSample) (i : Fin 3) : Bool :=
  if i = 0 then parity (pairParent k x) 0
  else if i = 1 then parity (pairParent k x) 0 ^^ pairFlip k x 0
  else parity (pairParent k x) 2

def pairChild (k : Fin 3) (x : PairSample) (i : Fin 2) : Pattern :=
  intervalPattern (oddColumn (pairParent k x))
    (pairTop k x i.castSucc) (pairTop k x i.succ)

def pairUse (k : Fin 3) (x : PairSample) (i : Fin 3) (edge : Bool) : ℕ :=
  edgeUse (oddColumn (pairParent k x)) (pairTop k x i) x.2.2 edge

theorem pairUse_selected_sum (k : Fin 3) (r : Fin 6) (flip : Bool)
    (i : Fin 3) (edge : Bool) :
    ∑ selected : Bool, pairUse k (r, flip, selected) i edge =
      if oddColumn (root k r) then
        if pairTop k (r, flip, false) i = edge then 2 else 0
      else 2 := by
  simpa [Fintype.sum_bool, pairUse, pairParent, pairTop, pairFlip] using
    edgeUse_selected_sum (oddColumn (root k r))
      (pairTop k (r, flip, false) i) edge

/-- The output law at each child. -/
def pairLaw (k : Fin 3) (s : Fin 4) (b : Bool) : ℝ :=
  if k = 0 then (corner 0 s b + corner 2 s b) / 2 else corner 0 s b

private def rootFrequency (k : Fin 3) (s : Fin 4) : ℕ :=
  if k = 0 then if s = 3 then 0 else 1
  else if k = 1 then if s = 1 then 2 else if s = 3 then 1 else 0
  else if s = 0 then 2 else if s = 3 then 1 else 0

private theorem root_count (k : Fin 3) (s : Fin 4) (b : Bool) :
    (∑ r : Fin 6, if root k r = (s, b) then 1 else 0) = rootFrequency k s := by
  fin_cases k <;> fin_cases s <;> cases b <;> decide

private theorem root_frequency (k : Fin 3) (s : Fin 4) (b : Bool) :
    (rootFrequency k s : ℝ) = 6 * corner k s b := by
  fin_cases k <;> fin_cases s <;> cases b <;>
    simp [rootFrequency, corner] <;> norm_num

theorem pair_root (k : Fin 3) : Projects (pairWeight k) (pairParent k) (corner k) := by
  intro s b
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ r : Fin 6, if root k r = (s, b) then (1 / 6 : ℝ) else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases h : root k r = (s, b)
      · simp [pairWeight, pairParent, h, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
      · simp [pairWeight, pairParent, h, Fintype.sum_prod_type, Fintype.sum_bool]
    _ = (1 / 6 : ℝ) * ∑ r : Fin 6, if root k r = (s, b) then 1 else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      split <;> norm_num
    _ = (1 / 6 : ℝ) * rootFrequency k s := by
      rw [show (∑ r : Fin 6, if root k r = (s, b) then (1 : ℝ) else 0) =
        rootFrequency k s by exact_mod_cast root_count k s b]
    _ = corner k s b := by rw [root_frequency k s b]; ring

private def pairFrequency (k : Fin 3) (s : Fin 4) : ℕ :=
  if k = 0 then if s = 0 then 6 else 2 else if s = 3 then 0 else 4

private theorem pair_frequency (k : Fin 3) (s : Fin 4) (b : Bool) :
    (pairFrequency k s : ℝ) = 24 * pairLaw k s b := by
  fin_cases k <;> fin_cases s <;> cases b <;>
    simp [pairFrequency, pairLaw, corner] <;> norm_num

private theorem pair_child_count (k : Fin 3) (i : Fin 2) (s : Fin 4) (b : Bool) :
    (∑ x : PairSample, if pairChild k x i = (s, b) then 1 else 0) =
      pairFrequency k s := by
  simp only [PairSample, Fintype.sum_prod_type, Fintype.sum_bool]
  decide +revert

theorem pair_child (k : Fin 3) (i : Fin 2) :
    Projects (pairWeight k) (fun x => pairChild k x i) (pairLaw k) := by
  intro s b
  change (∑ x : PairSample, if pairChild k x i = (s, b) then 1 / 24 else 0) = _
  rw [show (∑ x : PairSample, if pairChild k x i = (s, b) then 1 / 24 else 0) =
      (1 / 24 : ℝ) * ∑ x, if pairChild k x i = (s, b) then 1 else 0 by
    rw [mul_sum]; apply sum_congr rfl; intro x _; split <;> norm_num]
  rw [show (∑ x : PairSample, if pairChild k x i = (s, b) then (1 : ℝ) else 0) =
      pairFrequency k s by exact_mod_cast pair_child_count k i s b]
  rw [pair_frequency k s b]
  ring

theorem pair_child_region (k : Fin 3) :
    Complementary (pairLaw k) ∧ FeasibleRegion (pairLaw k) ∧
      xorMass (pairLaw k) 0 3 ≤ 2 / 3 := by
  apply triangle_iff.mpr
  fin_cases k
  · exact ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
      fun s b => by simp [pairLaw]; ring⟩
  all_goals
    exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      fun s b => by simp [pairLaw]⟩

theorem pair_child_xor (k : Fin 3) : xorMass (pairLaw k) 0 2 = 2 / 3 := by
  fin_cases k <;>
    simp [pairLaw, xorMass, corner, stateBit, baseBit, Fin.sum_univ_four,
      Fintype.sum_bool] <;> norm_num

theorem pair_use_positive (k : Fin 3) (x : PairSample) (i : Fin 3) :
    0 < pairUse k x i false + pairUse k x i true :=
  edgeUse_total_positive _ _ _

/-- Mean use of one edge in the internal column. -/
theorem pair_bound (k : Fin 3) (edge : Bool) :
    (∑ x, pairWeight k x * (pairUse k x 1 edge : ℝ)) ≤ 2 / 3 := by
  have hc (k : Fin 3) (edge : Bool) :
      (∑ r : Fin 6, ∑ flip : Bool, ∑ selected : Bool,
        pairUse k (r, flip, selected) 1 edge) ≤ 16 := by
    simp_rw [pairUse_selected_sum]
    fin_cases k <;> cases edge <;>
      simp [pairTop, pairFlip, pairParent, root, oddColumn, parity, stateBit, baseBit,
        Fin.sum_univ_six]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [pairWeight]
  simp_rw [← mul_sum]
  have hc' : ((∑ r : Fin 6, ∑ flip : Bool, ∑ selected : Bool,
      pairUse k (r, flip, selected) 1 edge : ℕ) : ℝ) ≤ 16 := by
    exact_mod_cast hc k edge
  norm_num at hc' ⊢
  linarith

#print axioms pair_root
#print axioms pair_child
#print axioms pair_child_region
#print axioms pair_bound

end
end CutParityLaw.Cycle
