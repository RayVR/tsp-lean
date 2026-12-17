import OrdinaryProjectedExclusion

namespace SelectedCutGeometry

def line (x y : ℝ) : ℝ := |x-y|

/-- Two left-to-right edges, compared to the two edges staying within their
respective sides. The gap is exact for either ordering inside each side. -/
theorem line_gain (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    line a b + line c d - line a c - line b d =
      2 * (min b d - max a c) := by
  unfold line
  rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
  rcases le_total a c with h|h <;> rcases le_total b d with k|k
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr k),
      min_eq_left k, max_eq_right h]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr k),
      min_eq_right k, max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr k),
      min_eq_left k, max_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr k),
      min_eq_right k, max_eq_left h]; ring

theorem lower_gain (a b c d U g : ℝ) (hg : 0 ≤ g)
    (ha : a ≤ U) (hc : c ≤ U) (hb : U+g ≤ b) (hd : U+g ≤ d) :
    2*g ≤ line a b + line c d - line a c - line b d := by
  rw [line_gain a b c d (by linarith) (by linarith)]
  have hL : max a c ≤ U := max_le ha hc
  have hR : U+g ≤ min b d := le_min hb hd
  linarith only [hL,hR]

/-- General signed residual criterion. Endpoint potentials cancel exactly. -/
theorem residual_exchange {V : Type*} (x p : V → ℝ) (r : V → V → ℝ)
    (a b c d : V) (U g : ℝ) (hg : 0 ≤ g)
    (ha : x a ≤ U) (hc : x c ≤ U) (hb : U+g ≤ x b) (hd : U+g ≤ x d)
    (hr : r a c + r b d - r a b - r c d < 2*g) :
    let cost i j := line (x i) (x j) + p i + p j + r i j
    cost a c + cost b d < cost a b + cost c d := by
  dsimp only
  have h := lower_gain (x a) (x b) (x c) (x d) U g hg ha hc hb hd
  linarith only [h,hr]

theorem uniform_exchange {V : Type*} (x p : V → ℝ) (r : V → V → ℝ)
    (a b c d : V) (U g ε : ℝ) (hg : 0 ≤ g) (hε : 2*ε < g)
    (ha : x a ≤ U) (hc : x c ≤ U) (hb : U+g ≤ x b) (hd : U+g ≤ x d)
    (hr : ∀ i j, |r i j| ≤ ε) :
    let cost i j := line (x i) (x j) + p i + p j + r i j
    cost a c + cost b d < cost a b + cost c d := by
  apply residual_exchange x p r a b c d U g hg ha hc hb hd
  linarith only [hε,(abs_le.mp (hr a c)).2,(abs_le.mp (hr b d)).2,
    (abs_le.mp (hr a b)).1,(abs_le.mp (hr c d)).1]

/-- True ordinary orthogonal distances need only charge the two added edges.
Their tail lengths bounded by τ<g suffice, even at zero axial separation. -/
theorem orthogonal_exchange {V : Type*} (x : V → ℝ) (t : V → V → ℝ)
    (a b c d : V) (U g τ : ℝ) (hg : 0 ≤ g) (hτ : τ < g)
    (ha : x a ≤ U) (hc : x c ≤ U) (hb : U+g ≤ x b) (hd : U+g ≤ x d)
    (hAC : |t a c| ≤ τ) (hBD : |t b d| ≤ τ) :
    let cost i j := OrdinaryProjectedExclusion.ordinary (line (x i) (x j)) (t i j)
    cost a c + cost b d < cost a b + cost c d := by
  open OrdinaryProjectedExclusion in
  have htail (i j : V) (h : |t i j| ≤ τ) :
      ordinary (line (x i) (x j)) (t i j) - line (x i) (x j) ≤ τ := by
    have h' := inflation_le_tail (line (x i) (x j)) |t i j| (abs_nonneg _) (abs_nonneg _)
    simpa only [ordinary, sq_abs] using h'.trans h
  open OrdinaryProjectedExclusion in
  have h₁ := inflation_nonneg (line (x a) (x b)) (t a b)
  open OrdinaryProjectedExclusion in
  have h₂ := inflation_nonneg (line (x c) (x d)) (t c d)
  have h := lower_gain (x a) (x b) (x c) (x d) U g hg ha hc hb hd
  dsimp only
  linarith only [h,h₁,h₂,htail a c hAC,htail b d hBD,hτ]

#print axioms line_gain
#print axioms lower_gain
#print axioms residual_exchange
#print axioms uniform_exchange
#print axioms orthogonal_exchange
end SelectedCutGeometry
