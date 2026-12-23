import ManyPairs.SixRates

/-!
# Sharpness of the one-third separation bound
-/

namespace RailBridge.Paired.SeparationSharp
open Finset Uniform
open scoped Classical
noncomputable section

abbrev City := Fin 9
abbrev Edge := Fin 18

/-- Two triangles and three vertices that meet two vertices of each triangle. -/
def graph : Edge → City × City := ![
  (0, 1), (1, 2), (2, 0),
  (3, 4), (4, 5), (5, 3),
  (6, 1), (6, 2), (6, 4), (6, 5),
  (7, 0), (7, 2), (7, 3), (7, 5),
  (8, 0), (8, 1), (8, 3), (8, 4)]

/-- The three vertices outside the triangles. -/
def center : Fin 3 → City := ![6, 7, 8]

/-- The two links from a center to the first triangle. -/
def mark : Fin 3 → Finset Edge := ![{6, 7}, {10, 11}, {14, 15}]

private def cutBounds (f : City → Bool) : Prop :=
  ((∃ i j, f i ≠ f j) → 4 ≤ boundary graph f) ∧
  (2 ≤ (univ.filter fun v => f v = true).card →
    2 ≤ (univ.filter fun v => f v = false).card → 6 ≤ boundary graph f)

private theorem cut_bounds (f : City → Bool) : cutBounds f := by
  have h : ∀ a b c d e i j m n : Bool,
      cutBounds ![a, b, c, d, e, i, j, m, n] := by
    unfold cutBounds
    decide +kernel
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := by
    funext x
    fin_cases x <;> rfl
  rw [hf]
  exact h _ _ _ _ _ _ _ _ _

/-- The example graph is loopless. -/
theorem loopless : ∀ e, (graph e).1 ≠ (graph e).2 := by
  decide +kernel

/-- Each vertex of the example graph has degree four. -/
theorem quartic : Quartic graph := by
  refine ⟨by decide +kernel, ?_⟩
  intro f hf
  exact (cut_bounds f).1 hf

/-- Each proper cut of the example graph has at least six edges. -/
theorem six_cuts : SixCuts graph := by
  intro S hS hSc
  apply (cut_bounds _).2
  · simpa using hS
  · have h : (univ.filter fun v => decide (v ∈ S) = false) = Sᶜ := by
      ext v
      simp
    rwa [h]

/-- The example graph has at least four vertices. -/
theorem four_vertices : 4 ≤ Fintype.card City := by
  decide

/-- Each marked set is a pair in the star of its center. -/
theorem mark_pair : ∀ j, mark j ⊆ star graph (center j) ∧ (mark j).card = 2 := by
  decide +kernel

/-- The centers are distinct. -/
theorem center_injective : Function.Injective center := by
  decide +kernel

/-- Each edge has one half of the total row rate. -/
def rate (k : ℕ) (_ : Edge) : ℕ := k / 2

/-- The third separation exceeds two thirds when `3 * a < k`. -/
def separation (k a : ℕ) : Fin 3 → ℕ := ![a, a, k - a]

private theorem pair_triangle_const {n z : ℕ} {B : Finset Edge}
    (hB : B.card = 2) (hz : z ≤ 2 * n) :
    PairTriangle (2 * n) (rate (2 * n)) B z := by
  have hsum : (∑ e ∈ B, rate (2 * n) e) = 2 * n := by
    simp [rate, hB]
  unfold PairTriangle
  rw [hsum]
  simp only [rate, Nat.mul_div_cancel_left]
  constructor
  · exact hz
  constructor
  · omega
  · intro e he
    omega

/-- The marked pairs and their complements pass the pair tests. -/
theorem pair_tests {k a : ℕ} (hk : Even k) (ha : 3 * a < k) :
    ∀ j, PairTriangle k (rate k) (mark j) (separation k a j) ∧
      PairTriangle k (rate k) (star graph (center j) \ mark j)
        (separation k a j) := by
  obtain ⟨n, rfl⟩ := hk
  intro j
  have hz : separation (n + n) a j ≤ n + n := by
    fin_cases j <;> simp [separation] <;> omega
  have hcomp : (star graph (center j) \ mark j).card = 2 := by
    rw [card_sdiff (mark_pair j).1, quartic.degree, (mark_pair j).2]
  constructor
  · simpa [two_mul] using
      (pair_triangle_const (n := n) (z := separation (n + n) a j)
        (mark_pair j).2 (by simpa [two_mul] using hz))
  · simpa [two_mul] using
      (pair_triangle_const (n := n) (z := separation (n + n) a j)
        hcomp (by simpa [two_mul] using hz))

/-- Each vertex passes the local parity test. -/
theorem local_tests {k : ℕ} (hk : Even k) :
    ∀ x, LocalParity k (rate k) (star graph x) := by
  obtain ⟨n, rfl⟩ := hk
  intro x
  apply local_of_sum (t := fun _ : Edge => 2)
  · intro e
    simp only [rate, Nat.add_div_left, Nat.reduceDiv, zero_add]
    omega
  · simp [quartic.degree x]

private def firstTriangle : Finset City := {0, 1, 2}

private theorem first_border :
    border graph firstTriangle = mark 0 ∪ mark 1 ∪ mark 2 := by
  decide +kernel

private theorem mark_disjoint :
    Disjoint (mark 0) (mark 1) ∧ Disjoint (mark 0 ∪ mark 1) (mark 2) := by
  decide +kernel

private theorem row_border_card (X : Finset Edge) :
    (X ∩ border graph firstTriangle).card =
      (X ∩ mark 0).card + (X ∩ mark 1).card + (X ∩ mark 2).card := by
  have hd01 : Disjoint (X ∩ mark 0) (X ∩ mark 1) :=
    Disjoint.mono inter_subset_right inter_subset_right mark_disjoint.1
  have hd012 : Disjoint ((X ∩ mark 0) ∪ (X ∩ mark 1)) (X ∩ mark 2) :=
    Disjoint.mono
      (union_subset (inter_subset_right.trans subset_union_left)
        (inter_subset_right.trans subset_union_right))
      inter_subset_right mark_disjoint.2
  rw [first_border, inter_union_distrib_left, inter_union_distrib_left]
  rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01]

private theorem odd_third_le {m n t : ℕ} (h : Even (m + n + t)) :
    (if Odd t then 1 else 0) ≤
      (if Odd m then 1 else 0) + (if Odd n then 1 else 0) := by
  by_cases ht : Odd t
  · by_cases hm : Odd m
    · simp [ht, hm]
    · by_cases hn : Odd n
      · simp [ht, hn]
      · have hem : Even m := Nat.not_odd_iff_even.mp hm
        have hen : Even n := Nat.not_odd_iff_even.mp hn
        have hemn : Even (m + n) :=
          Nat.even_add.mpr ⟨fun _ => hen, fun _ => hem⟩
        have het : Even t := (Nat.even_add.mp h).mp hemn
        exact (Nat.not_even_iff_odd.mpr ht het).elim
  · simp [ht]

private theorem row_separation (X : Finset Edge) (he : EvenState graph X) :
    (if Odd (X ∩ mark 2).card then 1 else 0) ≤
      (if Odd (X ∩ mark 0).card then 1 else 0) +
        (if Odd (X ∩ mark 1).card then 1 else 0) := by
  apply odd_third_le
  rw [← row_border_card]
  exact even_inter_border he firstTriangle

/-- No even-row law has these three separation rates. -/
theorem no_rows {k a : ℕ} (ha : 3 * a < k) :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k * q) → Finset Edge,
      (∀ i, EvenState graph (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * rate k e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ mark j).card then 1 else 0) =
        q * separation k a j := by
  rintro ⟨q, hq, X, he, _hf, ho⟩
  have hs := sum_le_sum (s := univ) fun i _ => row_separation (X i) (he i)
  rw [sum_add_distrib, ho 2, ho 0, ho 1] at hs
  simp only [separation, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons] at hs
  have hs' : q * (k - a) ≤ q * (a + a) := by
    simpa [Nat.mul_add] using hs
  have hka : k - a ≤ a + a := Nat.le_of_mul_le_mul_left hs' hq
  omega

/-- The symmetric interval for the separation rates cannot increase. -/
theorem one_third_sharp {k a : ℕ} (hk : Even k)
    (ha : 3 * a < k) :
    Quartic graph ∧ (∀ e, (graph e).1 ≠ (graph e).2) ∧ SixCuts graph ∧
      4 ≤ Fintype.card City ∧
      (∀ j, mark j ⊆ star graph (center j) ∧ (mark j).card = 2) ∧
      Function.Injective center ∧
      (∀ x, (∀ j, center j ≠ x) → LocalParity k (rate k) (star graph x)) ∧
      (∀ j, PairTriangle k (rate k) (mark j) (separation k a j) ∧
        PairTriangle k (rate k) (star graph (center j) \ mark j)
          (separation k a j)) ∧
      ¬ ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k * q) → Finset Edge,
        (∀ i, EvenState graph (X i)) ∧
        (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * rate k e) ∧
        ∀ j, (∑ i, if Odd (X i ∩ mark j).card then 1 else 0) =
          q * separation k a j := by
  refine ⟨quartic, loopless, six_cuts, four_vertices, mark_pair, center_injective,
    ?_, pair_tests hk ha, no_rows ha⟩
  intro x _
  exact local_tests hk x

#print axioms quartic
#print axioms six_cuts
#print axioms pair_tests
#print axioms local_tests
#print axioms no_rows
#print axioms one_third_sharp

end
end RailBridge.Paired.SeparationSharp
