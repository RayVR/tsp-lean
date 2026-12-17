import PrismDetour
import Localizing
import SubtourSquares

/-!
The prism subtour relaxation uses square expansions of the matching moments.
-/

namespace DetourTransfer

open Finset Localizing PrismDetour LiftedSubtour

variable {I : Type} [LinearOrder I] [Fintype I]

/-- The value of a quadratic moment test. -/
noncomputable def quadratic {E T : Type} [DecidableEq E] [Fintype T]
    (F : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) : ℝ :=
  ∑ i : T, ∑ j : T, y i * y j * F (S i ∪ S j)

/-- Each prism square test expands into matching square tests. -/
def SquareExpansion (d : ℕ) (σ : Equiv.Perm I)
    (m : Finset (I × I) → ℝ) (M : Finset (City I × City I) → ℝ) : Prop :=
  ∀ (T : Type) (instT : Fintype T) (S : T → Finset (City I × City I)) (y : T → ℝ),
    (∀ i, (S i).card ≤ d) →
    ∃ (R : Type) (instR : Fintype R) (A : R → Finset (I × I)) (z : R → ℝ),
      (∀ i, (A i).card ≤ d) ∧
      @quadratic (City I × City I) T inferInstance instT M S y =
        @quadratic (I × I) R inferInstance instR m A z ∧
      ∀ f,
        @quadratic (City I × City I) T inferInstance instT
            (fun U => M (insert f U)) S y =
          ∑ e ∈ event σ f,
            @quadratic (I × I) R inferInstance instR
              (fun U => m (insert e U)) A z

/-- Each nonnegative matching circulation gives a certified lifted prism point. -/
def CertifiesLifts (σ : Equiv.Perm I) : Prop :=
  ∀ (q : ℝ), 0 ≤ q → ∀ w : I → I → ℝ,
    (∀ i j, 0 ≤ w i j) →
    (∀ i j, w i j = w j i) →
    (∀ i, w i i = 0) →
    (∀ i, ∑ j, w i j = q) →
    feasible q (liftEdges σ w) ∧
      FractionalCuts.objective CombGap.cost (liftEdges σ w) =
        12 * (Fintype.card I : ℝ) * q

/-- Data produced from one expanded square test. -/
def SquareTest (σ : Equiv.Perm I)
    (M : Finset (City I × City I) → ℝ)
    {T : Type} [Fintype T] (S : T → Finset (City I × City I)) (y : T → ℝ) : Prop :=
  ∃ (q : ℝ) (w : I → I → ℝ),
    quadratic M S y = q ∧
    (∀ f, quadratic (fun U => M (insert f U)) S y = liftEdges σ w f.1 f.2) ∧
    feasible q (liftEdges σ w) ∧
    FractionalCuts.objective CombGap.cost (liftEdges σ w) =
      12 * (Fintype.card I : ℝ) * q

private theorem quadratic_nonneg {E T : Type} [DecidableEq E] [Fintype T]
    {d : ℕ} {F : Finset E → ℝ} (hF : PSD d F)
    (S : T → Finset E) (y : T → ℝ) (hS : ∀ i, (S i).card ≤ d) :
    0 ≤ quadratic F S y :=
  hF T S y hS

private theorem union_card_lt {d k : ℕ} (hdk : 2 * d < k)
    {E : Type} [DecidableEq E] {A B : Finset E}
    (hA : A.card ≤ d) (hB : B.card ≤ d) : (A ∪ B).card < k := by
  calc
    (A ∪ B).card ≤ A.card + B.card := card_union_le A B
    _ ≤ 2 * d := by omega
    _ < k := hdk

private theorem sum_quadratic {E T J : Type} [DecidableEq E] [Fintype T] [Fintype J]
    (F : J → Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    ∑ a : J, quadratic (F a) S y = quadratic (fun U => ∑ a : J, F a U) S y := by
  unfold quadratic
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

private theorem quadratic_add {E T : Type} [DecidableEq E] [Fintype T]
    (F G : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => F U + G U) S y = quadratic F S y + quadratic G S y := by
  unfold quadratic
  simp only [mul_add, sum_add_distrib]

private theorem quadratic_sub {E T : Type} [DecidableEq E] [Fintype T]
    (F G : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => F U - G U) S y = quadratic F S y - quadratic G S y := by
  unfold quadratic
  simp only [mul_sub, sum_sub_distrib]

private theorem quadratic_const_mul {E T : Type} [DecidableEq E] [Fintype T]
    (c : ℝ) (F : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => c * F U) S y = c * quadratic F S y := by
  unfold quadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem quadratic_finset_sum {E T J : Type} [DecidableEq E] [Fintype T]
    (s : Finset J) (F : J → Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => ∑ a ∈ s, F a U) S y =
      ∑ a ∈ s, quadratic (F a) S y := by
  unfold quadratic
  simp only [Finset.mul_sum]
  calc
    (∑ i : T, ∑ j : T, ∑ a ∈ s, y i * y j * F a (S i ∪ S j)) =
        ∑ i : T, ∑ a ∈ s, ∑ j : T, y i * y j * F a (S i ∪ S j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a ∈ s, ∑ i : T, ∑ j : T, y i * y j * F a (S i ∪ S j) := by
          rw [Finset.sum_comm]

private theorem quadratic_linearResidual {E T : Type} [DecidableEq E] [Fintype T]
    (F : Finset E → ℝ) (constant : ℝ) (s : Finset E) (coeff : E → ℝ)
    (S : T → Finset E) (y : T → ℝ) :
    quadratic (linearResidual F constant s coeff) S y =
      constant * quadratic F S y +
        ∑ e ∈ s, coeff e * quadratic (fun U => F (insert e U)) S y := by
  unfold linearResidual
  rw [quadratic_add, quadratic_const_mul]
  rw [show quadratic (fun U => ∑ e ∈ s, coeff e * F (insert e U)) S y =
      ∑ e ∈ s, quadratic (fun U => coeff e * F (insert e U)) S y from
    quadratic_finset_sum s (fun e U => coeff e * F (insert e U)) S y]
  refine congrArg (constant * quadratic F S y + ·) ?_
  refine Finset.sum_congr rfl fun e _ =>
    quadratic_const_mul (coeff e) (fun U => F (insert e U)) S y

private theorem square_split {E : Type} [DecidableEq E] {d : ℕ}
    {F : Finset E → ℝ}
    (hzero : ∀ (T : Type) (instT : Fintype T) (S : T → Finset E) (y : T → ℝ),
      (∀ i, (S i).card ≤ d) → @quadratic E T inferInstance instT F S y = 0)
    {U : Finset E} (hU : U.card ≤ 2 * d) : F U = 0 := by
  by_cases hsmall : U.card ≤ d
  · have h := hzero Unit inferInstance (fun _ => U) (fun _ => 1) (fun _ => hsmall)
    simpa [quadratic] using h
  · have hdU : d ≤ U.card := by omega
    obtain ⟨A, hAU, hAcard⟩ := exists_subset_card_eq hdU
    let B := U \ A
    have hBcard : B.card ≤ d := by
      dsimp only [B]
      rw [card_sdiff hAU, hAcard]
      omega
    have hUnion : A ∪ B = U := union_sdiff_of_subset hAU
    let S : Bool → Finset E := fun b => if b then B else A
    let yPos : Bool → ℝ := fun _ => 1
    let yNeg : Bool → ℝ := fun b => if b then -1 else 1
    have hcard : ∀ b, (S b).card ≤ d := by
      intro b
      cases b <;> simp [S, hAcard, hBcard]
    have hplus := hzero Bool inferInstance S yPos hcard
    have hminus := hzero Bool inferInstance S yNeg hcard
    simp only [quadratic, Fintype.sum_bool, S, yPos, yNeg, ↓reduceIte,
      Bool.false_eq_true, union_self, hUnion, union_comm B A] at hplus hminus
    linarith

section Transfer

variable {d k : ℕ} (hdk : 2 * d < k) (σ : Equiv.Perm I)
variable (m : Finset (I × I) → ℝ)
variable (hmnorm : m ∅ = 1) (hmpsd : PSD (d + 1) m)
variable (hmsymm : ∀ U i j, m (insert (i, j) U) = m (insert (j, i) U))
variable (hmdiag : ∀ U i, m (insert (i, i) U) = 0)
variable (hmrow : ∀ U, U.card < k → ∀ i, ∑ j, m (insert (i, j) U) = m U)
variable (M : Finset (City I × City I) → ℝ)
variable (hMnorm : M ∅ = 1) (hMpsd : PSD (d + 1) M)
variable (hexpand : SquareExpansion d σ m M) (hcert : CertifiesLifts σ)

include hdk hmpsd hmsymm hmdiag hmrow hexpand hcert

/-- One square test of `M` gives a feasible lifted matching point. -/
theorem square_test (T : Type) (instT : Fintype T)
    (S : T → Finset (City I × City I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d) :
    @SquareTest I inferInstance inferInstance σ M T instT S y := by
  obtain ⟨R, instR, A, z, hA, hbase, hedge⟩ := hexpand T instT S y hS
  let q := @quadratic (I × I) R inferInstance instR m A z
  let w : I → I → ℝ := fun i j =>
    @quadratic (I × I) R inferInstance instR (fun U => m (insert (i, j) U)) A z
  have hq : 0 ≤ q := by
    exact hmpsd R A z fun i => Nat.le_succ_of_le (hA i)
  have hw_nonneg : ∀ i j, 0 ≤ w i j := by
    intro i j
    exact (psd_insert hmpsd (i, j)) R A z hA
  have hw_symm : ∀ i j, w i j = w j i := by
    intro i j
    unfold w quadratic
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change z a * z b * m (insert (i, j) (A a ∪ A b)) =
      z a * z b * m (insert (j, i) (A a ∪ A b))
    rw [hmsymm]
  have hw_diag : ∀ i, w i i = 0 := by
    intro i
    unfold w quadratic
    simp_rw [hmdiag]
    simp
  have hw_row : ∀ i, ∑ j, w i j = q := by
    intro i
    rw [sum_quadratic]
    unfold q quadratic
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change z a * z b * (∑ j, m (insert (i, j) (A a ∪ A b))) =
      z a * z b * m (A a ∪ A b)
    rw [hmrow (A a ∪ A b) (union_card_lt hdk (hA a) (hA b)) i]
  obtain ⟨hfeas, hobj⟩ := hcert q hq w hw_nonneg hw_symm hw_diag hw_row
  refine ⟨q, w, hbase, ?_, hfeas, hobj⟩
  intro f
  rw [hedge f]
  rfl

omit [LinearOrder I] hdk hmpsd hmsymm hmdiag hmrow hexpand hcert in
private theorem sum_cutEdges (f : City I → Bool) (g : City I → City I → ℝ) :
    ∑ e ∈ SubtourSquares.cutEdges f, g e.1 e.2 =
      ∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j), g i j := by
  unfold SubtourSquares.cutEdges
  rw [sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => by rw [sum_filter]

include hdk hmpsd hmsymm hmdiag hmrow hexpand hcert hMnorm hMpsd

/-- The matching system implies the prism subtour system by square expansion. -/
theorem subtourSOS_and_value :
    SubtourSquares.SubtourSOS d M ∧
      FractionalCuts.objective CombGap.cost (fun u v => M {(u, v)}) =
        12 * (Fintype.card I : ℝ) := by
  have hsquare := square_test hdk σ m hmpsd hmsymm hmdiag hmrow M hexpand hcert
  have hsymmM (U : Finset (City I × City I)) (hU : U.card ≤ 2 * d)
      (u v : City I) : M (insert (u, v) U) = M (insert (v, u) U) := by
    apply sub_eq_zero.mp
    apply square_split (d := d) (U := U) ?_ hU
    intro T instT S y hS
    obtain ⟨q, w, _, hedge, hfeas, _⟩ := hsquare T instT S y hS
    rw [quadratic_sub, hedge, hedge, hfeas.symm u v, sub_self]
  have hdiagM (U : Finset (City I × City I)) (hU : U.card ≤ 2 * d)
      (u : City I) : M (insert (u, u) U) = 0 := by
    apply square_split (d := d) (U := U) ?_ hU
    intro T instT S y hS
    obtain ⟨q, w, _, hedge, hfeas, _⟩ := hsquare T instT S y hS
    rw [hedge, hfeas.diag]
  have hrowM (U : Finset (City I × City I)) (hU : U.card ≤ 2 * d)
      (u : City I) : ∑ v, M (insert (u, v) U) = 2 * M U := by
    apply sub_eq_zero.mp
    apply square_split (d := d) (U := U) ?_ hU
    intro T instT S y hS
    obtain ⟨q, w, hbase, hedge, hfeas, _⟩ := hsquare T instT S y hS
    rw [quadratic_sub, quadratic_finset_sum univ,
      quadratic_const_mul, hbase]
    simp_rw [hedge]
    rw [hfeas.row_sum u, sub_self]
  have hsos : SubtourSquares.SubtourSOS d M := by
    refine ⟨hMnorm, hMpsd, ?_, hsymmM, hdiagM, hrowM⟩
    intro f hf
    intro T instT S y hS
    obtain ⟨q, w, hbase, hedge, hfeas, _⟩ := hsquare T instT S y hS
    change 0 ≤ quadratic (SubtourSquares.subtourResidual M f) S y
    unfold SubtourSquares.subtourResidual
    rw [quadratic_linearResidual, hbase]
    simp_rw [hedge]
    have hcut := hfeas.subtour f hf
    rw [← sum_cutEdges f (liftEdges σ w)] at hcut
    rw [← Finset.mul_sum]
    linarith
  refine ⟨hsos, ?_⟩
  obtain ⟨q, w, hbase, hedge, _, hobj⟩ :=
    hsquare Unit inferInstance (fun _ => ∅) (fun _ => 1) (fun _ => by simp)
  have hq : q = 1 := by
    simpa [quadratic, hMnorm] using hbase.symm
  have hx : (fun u v => M {(u, v)}) = liftEdges σ w := by
    funext u v
    have h := hedge (u, v)
    simpa [quadratic] using h
  rw [hx, hobj, hq, mul_one]

#print axioms square_test
#print axioms subtourSOS_and_value

end Transfer

end DetourTransfer
