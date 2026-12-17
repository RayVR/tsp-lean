import ConeSplit
import SignedPenalty

/-!
One constant controls the distance from each signed point to a tight cut face.
-/

namespace SignedPenalty

open Finset FractionalCuts LiftedSubtour TourHull LiteralLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut equations use the mass of a homogeneous moment table. -/
def TightAtMass (F : Finset (Finset V)) (m : Finset (V × V) → ℝ) : Prop :=
  ∀ A ∈ F, cutWeight (fun i j => m {(i,j)}) A = 2 * m ∅

/-- This property records one constant for all decompositions. -/
def SplitBound (d : ℕ) (F : Finset (Finset V)) (K : ℝ) : Prop :=
  ∀ m : Finset (V × V) → ℝ, Signed d m →
    ∃ a b : Finset (V × V) → ℝ,
      m = a + b ∧
      (∀ (S : Finset (V × V)) (N : List (V × V)),
        S.card + N.length ≤ d →
          feasible (eval a S N) (fun i j => eval a (insert (i,j) S) N)) ∧
      (∀ (S : Finset (V × V)) (N : List (V × V)),
        S.card + N.length ≤ d →
          feasible (eval b S N) (fun i j => eval b (insert (i,j) S) N)) ∧
      TightAtMass F a ∧
      b ∅ ≤ K * ∑ A ∈ F, (cutWeight (fun i j => m {(i,j)}) A - 2)

private theorem base_feasible {d : ℕ} {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N)) :
    feasible (m ∅) (fun i j => m {(i,j)}) := by
  simpa only [eval,insert_empty_eq] using htests ∅ [] (by simp)

private theorem tightAtMass_of_excess_zero {d : ℕ} (F : Finset (Finset V))
    (hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ)
    {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N))
    (he : excess F m = 0) : TightAtMass F m := by
  have hbase := base_feasible htests
  have hnonneg (A) (hA : A ∈ F) :
      0 ≤ cutWeight (fun i j => m {(i,j)}) A - 2 * m ∅ :=
    sub_nonneg.mpr (hbase.cut_lower (hp A hA).1 (hp A hA).2)
  rw [excess_eq] at he
  intro A hA
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp he A hA)

/-- One constant gives a face part and a small remainder for all signed points. -/
theorem split (d : ℕ) (F : Finset (Finset V))
    (hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ) :
    ∃ K : ℝ, 0 ≤ K ∧ SplitBound d F K := by
  obtain ⟨B,hB⟩ := tests_slacks (V := V) d
  obtain ⟨K,hK,h⟩ := ConePenalty.split B (excess F) (LinearMap.proj ∅)
  refine ⟨K,hK,?_⟩
  intro m hm
  obtain ⟨a,b,hab,ha,hb,hea,hmb⟩ :=
    h m ((hB m).mpr hm.tests) (excess_spec F hp hm).1
  refine ⟨a,b,hab,(hB a).mp ha,(hB b).mp hb,
    tightAtMass_of_excess_zero F hp ((hB a).mp ha) hea,?_⟩
  change b ∅ ≤ K * excess F m at hmb
  rw [excess_eq,hm.normalized] at hmb
  simpa only [mul_one] using hmb

private theorem edge_zero_of_mass_zero {d : ℕ} {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N))
    (hzero : m ∅ = 0) (i j : V) : m {(i,j)} = 0 := by
  have hbase := base_feasible htests
  exact le_antisymm ((hbase.le_q i j).trans hzero.le) (hbase.nonneg_x i j)

private theorem gap_nonneg_of_tests {d : ℕ} (c : V → V → ℝ) (v : ℝ)
    {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N))
    (hlower : ∀ n : Finset (V × V) → ℝ, Signed d n →
      v ≤ objective c (fun i j => n {(i,j)})) :
    0 ≤ gap c v m := by
  have hbase := base_feasible htests
  rcases hbase.nonneg_q.eq_or_lt with hzero|hpos
  · have hz : m ∅ = 0 := hzero.symm
    have hx := edge_zero_of_mass_zero htests hz
    simp [gap_eq,hz,objective,hx]
  · have hm := scale_tests htests hpos
    have hg : 0 ≤ gap c v ((m ∅)⁻¹ • m) := by
      rw [gap_eq,hm.normalized,mul_one]
      exact sub_nonneg.mpr (hlower _ hm)
    rw [map_smul,smul_eq_mul] at hg
    exact nonneg_of_mul_nonneg_right hg (inv_pos.mpr hpos)

private theorem normalized_tight {F : Finset (Finset V)}
    {m : Finset (V × V) → ℝ}
    (hpos : 0 < m ∅) (htight : TightAtMass F m) :
    Tight F (fun i j => ((m ∅)⁻¹ • m) {(i,j)}) := by
  intro A hA hn hp
  rw [show cutWeight (fun i j => ((m ∅)⁻¹ • m) {(i,j)}) A =
      (m ∅)⁻¹ * cutWeight (fun i j => m {(i,j)}) A by
    simp [cutWeight,crossWeight,Finset.mul_sum]]
  rw [htight A hA]
  field_simp

private theorem gap_nonneg_of_tight_tests {d : ℕ} (F : Finset (Finset V))
    (c : V → V → ℝ) (v : ℝ) {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N))
    (htight : TightAtMass F m)
    (hlower : ∀ n : Finset (V × V) → ℝ, Signed d n →
      Tight F (fun i j => n {(i,j)}) → v ≤ objective c (fun i j => n {(i,j)})) :
    0 ≤ gap c v m := by
  have hbase := base_feasible htests
  rcases hbase.nonneg_q.eq_or_lt with hzero|hpos
  · have hz : m ∅ = 0 := hzero.symm
    have hx := edge_zero_of_mass_zero htests hz
    simp [gap_eq,hz,objective,hx]
  · have hm := scale_tests htests hpos
    have ht := normalized_tight hpos htight
    have hg : 0 ≤ gap c v ((m ∅)⁻¹ • m) := by
      rw [gap_eq,hm.normalized,mul_one]
      exact sub_nonneg.mpr (hlower _ hm ht)
    rw [map_smul,smul_eq_mul] at hg
    exact nonneg_of_mul_nonneg_right hg (inv_pos.mpr hpos)

/-- The same constant gives an objective bound. -/
theorem objective_stability (d : ℕ) (F : Finset (Finset V))
    (hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ) :
    ∃ K : ℝ, 0 ≤ K ∧ SplitBound d F K ∧
      ∀ (c : V → V → ℝ) (b₀ v : ℝ), b₀ ≤ v →
      (∀ m : Finset (V × V) → ℝ, Signed d m →
        b₀ ≤ objective c (fun i j => m {(i,j)})) →
      (∀ m : Finset (V × V) → ℝ, Signed d m →
        Tight F (fun i j => m {(i,j)}) → v ≤ objective c (fun i j => m {(i,j)})) →
      ∀ m : Finset (V × V) → ℝ, Signed d m →
        let x := fun i j => m {(i,j)}
        let e := ∑ A ∈ F, (cutWeight x A - 2)
        v - objective c x ≤ K * e * (v - b₀) := by
  obtain ⟨K,hK,hKsplit⟩ := split d F hp
  refine ⟨K,hK,hKsplit,?_⟩
  intro c b₀ v hbv hbase hface m hm x e
  obtain ⟨a,b,hab,ha,hb,hatight,hbmass⟩ := hKsplit m hm
  have hga : 0 ≤ gap c v a := gap_nonneg_of_tight_tests F c v ha hatight hface
  have hgb : 0 ≤ gap c b₀ b := gap_nonneg_of_tests c b₀ hb hbase
  have hadd : gap c v m = gap c v a + gap c v b := by rw [hab,map_add]
  have hmass : m ∅ = a ∅ + b ∅ := by rw [hab,Pi.add_apply]
  have hfirst : v - objective c x ≤ b ∅ * (v - b₀) := by
    simp only [gap_eq] at hga hgb hadd
    rw [hm.normalized,mul_one] at hadd
    dsimp [x]
    linarith
  have hfactor : 0 ≤ v - b₀ := sub_nonneg.mpr hbv
  exact hfirst.trans (mul_le_mul_of_nonneg_right hbmass hfactor)

/-- A small total cut gap gives a tight signed point with close edge values. -/
theorem tight_point_close_of_split {d : ℕ} {F : Finset (Finset V)} {K : ℝ}
    (hsplit : SplitBound d F K)
    (m : Finset (V × V) → ℝ) (hm : Signed d m)
    (hsmall : K * (∑ A ∈ F, (cutWeight (fun i j => m {(i,j)}) A - 2)) < 1) :
    ∃ n : Finset (V × V) → ℝ, Signed d n ∧ Tight F (fun i j => n {(i,j)}) ∧
      ∀ i j : V,
        |m {(i,j)} - n {(i,j)}| ≤
          K * ∑ A ∈ F, (cutWeight (fun u v => m {(u,v)}) A - 2) := by
  obtain ⟨a,b,hab,ha,hb,hatight,hbmass⟩ := hsplit m hm
  have hbbase := base_feasible hb
  have hb0 : 0 ≤ b ∅ := hbbase.nonneg_q
  have hmass : a ∅ + b ∅ = 1 := by
    rw [← hm.normalized,hab,Pi.add_apply]
  have ha0 : 0 < a ∅ := by
    have : b ∅ < 1 := lt_of_le_of_lt hbmass hsmall
    linarith
  let n := (a ∅)⁻¹ • a
  have hn : Signed d n := scale_tests ha ha0
  have hntight : Tight F (fun i j => n {(i,j)}) := normalized_tight ha0 hatight
  refine ⟨n,hn,hntight,?_⟩
  intro i j
  have habase := base_feasible ha
  have haEdge0 : 0 ≤ a {(i,j)} := habase.nonneg_x i j
  have haEdgeLe : a {(i,j)} ≤ a ∅ := habase.le_q i j
  have hbEdge0 : 0 ≤ b {(i,j)} := hbbase.nonneg_x i j
  have hbEdgeLe : b {(i,j)} ≤ b ∅ := hbbase.le_q i j
  have hcoef : 0 ≤ b ∅ * (a ∅)⁻¹ := mul_nonneg hb0 (inv_nonneg.mpr ha0.le)
  have hterm0 : 0 ≤ (b ∅ * (a ∅)⁻¹) * a {(i,j)} :=
    mul_nonneg hcoef haEdge0
  have htermLe : (b ∅ * (a ∅)⁻¹) * a {(i,j)} ≤ b ∅ := by
    calc
      (b ∅ * (a ∅)⁻¹) * a {(i,j)} ≤
          (b ∅ * (a ∅)⁻¹) * a ∅ :=
        mul_le_mul_of_nonneg_left haEdgeLe hcoef
      _ = b ∅ := by field_simp
  have hedge : m {(i,j)} - n {(i,j)} =
      b {(i,j)} - (b ∅ * (a ∅)⁻¹) * a {(i,j)} := by
    change m {(i,j)} - (a ∅)⁻¹ * a {(i,j)} = _
    rw [hab,Pi.add_apply]
    field_simp
    nlinarith
  rw [hedge,abs_le]
  constructor <;> linarith

#print axioms split
#print axioms objective_stability
#print axioms tight_point_close_of_split

end SignedPenalty
