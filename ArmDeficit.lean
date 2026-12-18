import ThresholdSpread

/-!
# The cost after a common price shift

The endpoint prices remove an integer cost from each edge.
The residual price of an edge gives a lower bound for its error
when the adjusted length is less than a full period.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [DecidableEq V] in
/-- A sufficiently long interval of constant prices gives a sum two below the target. -/
theorem constant_threshold_sum
    {k M : ℕ} (q : V → ℕ) (p : V → ℕ)
    (hk : 0 < k) (a : ℕ) (ha : a < k) (hp : thresholdPrice k q a = p)
    (hlevel : ∀ u < k, (∑ v, thresholdPrice k q u v) + 2 ≤ M)
    (R : Finset ℕ) (hr : R ⊆ range k)
    (heq : ∀ u ∈ R, thresholdPrice k q u = p)
    (hsmall : k*M < (∑ i, q i) + 2*k + R.card) :
    (∑ i, p i) + 2 = M := by
  have hle := hlevel a ha
  rw [hp] at hle
  by_contra h
  have hbound (u) (hu : u ∈ range k) :
      (∑ v, thresholdPrice k q u v) + 2 + (if u ∈ R then 1 else 0) ≤ M := by
    have ht := hlevel u (mem_range.mp hu)
    split
    · rename_i hmem
      rw [heq u hmem]
      omega
    · omega
  have ht := sum_le_sum hbound
  rw [sum_add_distrib,sum_add_distrib,thresholdPrice_sum hk q,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hr] at ht
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at ht
  omega

omit [Fintype V] [DecidableEq V] in
private theorem charge_identity {k : ℕ} (hk : 0 < k)
    (D : V → V → ℕ) (q p : V → ℕ) (f : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j))
    (hprice : ∀ i j, 2 * armPrice k q D i j = p i + p j + 2 * f i j) (i j : V) :
    (armError k q D i j : ℝ) + D i j +
      ((q i : ℝ) - k * (p i : ℝ)) + ((q j : ℝ) - k * (p j : ℝ)) =
      2 * k * (f i j : ℝ) := by
  have h := arm_total hk q D i j (he i j)
  rw [mul_comm 2 k,mul_assoc,hprice] at h
  have hr := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hr
  linarith

omit [DecidableEq V] in
/-- The sum of the triangle errors counts each edge error with factor three halves. -/
theorem weigh_triError (hu : TripleWeights U) (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) :
    2 * weigh U (triError k q D) =
      3 * objective (fun i j => (armError k q D i j : ℝ)) (used U) := by
  rw [← smul_eq_mul,← map_smul,← weigh_perimeter hu]
  congr 1
  funext i j l
  simp only [triError,Pi.smul_apply,smul_eq_mul]
  ring

/-- Each positive residual cost gives a lower bound for the edge error. -/
theorem residual_error_bound (hu : TripleWeights U)
    (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) (f : V → V → ℕ)
    (s : V → ℝ)
    (hc : ∀ i j, (armError k q D i j : ℝ) + D i j + s i + s j =
      2 * k * (f i j : ℝ))
    (B : ℝ) (hpos : 0 ≤ B)
    (hB : ∀ i j, 0 < f i j → (D i j : ℝ) + s i + s j ≤ B) :
    3 * (2*k - B) * objective (fun i j => (f i j : ℝ)) (used U) ≤
      2 * weigh U (triError k q D) := by
  have hpt (i j) :
      (3 * (2*k - B)) * (f i j : ℝ) ≤ 3 * (armError k q D i j : ℝ) := by
    by_cases hz : f i j = 0
    · simp [hz]
    have ho : (1 : ℝ) ≤ f i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    linarith only [hc i j,hB i j (Nat.pos_of_ne_zero hz),mul_le_mul_of_nonneg_left ho hpos]
  rw [weigh_triError hu,← objective_mul,← objective_mul]
  exact objective_mono hu.feasible hpt

/-- At a threshold with deficit two, the residual has cost between four thirds and two.
The identity includes the error in the adjusted edge length. -/
theorem centered_residual
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (g : ℕ) (hg : L.card + (∑ v, q v) + g = k * ((L.card + ∑ v, q v) ⌈/⌉ k))
    (hgap : g < k) (hlarge : ∀ S ∈ L, large S)
    (a : ℕ) (ha : a < k)
    (hpar : ∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2)
    (hsum : (∑ i, thresholdPrice k q a i) + 2 = (L.card + ∑ v, q v) ⌈/⌉ k) :
    let p := thresholdPrice k q a
    let s := fun i => (q i : ℝ) - k * (p i : ℝ)
    ∃ f : V → V → ℕ, (∀ i j, f i j = f j i) ∧
      (4:ℝ)/3 < objective (fun i j => (f i j : ℝ)) (used U) ∧
      objective (fun i j => (f i j : ℝ)) (used U) < 2 ∧
      (∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j:ℝ)) x) ∧
      3 * k * (2 - objective (fun i j => (f i j : ℝ)) (used U)) +
        weigh U (triError k q (lengthSum L)) + totalSpare U L = 3*(g:ℝ) - L.card ∧
      (∀ i j, 2 * armPrice k q (lengthSum L) i j = p i + p j + 2 * f i j) ∧
      ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
        2 * k * (f i j : ℝ) := by
  intro p s
  let C := armPrice k q (lengthSum L)
  let f := parityResidual C p
  have hp := thresholdPrice_pair hk q (lengthSum L) he ha
  have hprice (i j) : 2 * C i j = p i + p j + 2 * f i j := by
    have ht : p i + p j ≤ 2 * C i j := hp i j
    have hpar' : p i % 2 = p j % 2 := hpar i j
    unfold f parityResidual
    omega
  have hs := arm_symmetric k L q
  have hsymm (i j) : f i j = f j i := by
    unfold f parityResidual C
    rw [hs,add_comm (p i)]
  have hf := (HalfCuts.TripleWeights.price_residual hu hn hk q L hL he hbad p hp hsum).2
  have hv : objective (fun i j => (C i j : ℝ)) (used U) =
      (∑ i, (p i : ℝ)) + objective (fun i j => (f i j : ℝ)) (used U) := by
    have heq : 2 * objective (fun i j => (C i j : ℝ)) (used U) =
        2 * (∑ i, (p i : ℝ)) + 2 * objective (fun i j => (f i j : ℝ)) (used U) := by
      rw [← objective_ends hu.feasible, ← objective_mul, ← objective_mul, ← objective_add]
      congr 1
      funext i j
      exact_mod_cast hprice i j
    linarith
  have hbase := two_periods hu hn hk L q hL he hbad
  have hcount : 2*k ≤ L.card + g := by omega
  have hlo := arm_payment hu.feasible hk q (lengthSum L) he
  simp only [Nat.cast_add,objective_add] at hlo
  change _ = 2 * (k : ℝ) * objective (fun i j => (C i j : ℝ)) (used U) - _ at hlo
  rw [hv] at hlo
  rw [← hsum] at hg
  have hgr := congrArg (Nat.cast : ℕ → ℝ) hg
  have hr' := Nat.cast_le (α := ℝ) |>.mpr hcount
  have hl' := Nat.cast_lt (α := ℝ) |>.mpr hgap
  have hns := totalSpare_nonneg hu L hlarge
  have ham := totalSpare_price hu L
  have her := objective_nonneg_of_entries hu.feasible
    (fun i j => Nat.cast_nonneg (α := ℝ) (armError k q (lengthSum L) i j))
  push_cast at hgr hr'
  refine ⟨f,hsymm,?_,hf.1,hf.2,?_,hprice,charge_identity hk _ _ _ _ he hprice⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hgr,hr',hlo,hl',hns,ham,her]
  · linarith only [hgr,hlo,ham,weigh_triError hu k q (lengthSum L)]

#print axioms centered_residual
#print axioms residual_error_bound


end
end HalfCuts
