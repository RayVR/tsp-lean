import Mathlib.Data.Nat.Size
import ViolationHeight

open scoped BigOperators Matrix

namespace IntegerFarkas

section BitSizeBounds

/-- Bit-length bound for certificate entries from rank or dimension `r` and input bit length `s`. -/
def entryBitBound (r s : ℕ) : ℕ :=
  max 1 (r * (r.size + s))

/-- One bit-length bound applies to certificate entries, dot products and subset sums. -/
def evalBitBound (L r s : ℕ) : ℕ :=
  L.size + r * r.size + (r + 1) * s

/-- Dimension factor for the term count of each sum in the integer equations. -/
def dimFactor (m n k : Type*) [Fintype m] [Fintype n] [Fintype k] : ℕ :=
  max (Fintype.card m + 1) (max (Fintype.card n) (Fintype.card k))

/-- The dimension factor is greater than or equal to `1`. -/
theorem one_le_dimFactor (m n k : Type*) [Fintype m] [Fintype n] [Fintype k] :
    1 ≤ dimFactor m n k :=
  le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)

/-- The bit length of a product is less than or equal to the sum of the bit lengths. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b) (Nat.zero_le a) (Nat.zero_le b)

/-- The bit length of a positive power `a ^ r` is less than or equal to `r * a.size`. -/
theorem size_pow_le_of_pos (a : ℕ) {r : ℕ} (hr : 0 < r) : (a ^ r).size ≤ r * a.size := by
  rw [Nat.size_le, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self a) hr.ne'

/-- For positive `r`, the bit length of `r!` is less than or equal to `r * r.size`. -/
theorem size_factorial_le_of_pos {r : ℕ} (hr : 0 < r) : r.factorial.size ≤ r * r.size :=
  (Nat.size_le_size (Nat.factorial_le_pow r)).trans (size_pow_le_of_pos r hr)

/-- The natural number `2 ^ s - 1` has bit length `s`. -/
theorem size_pow_two_sub_one (s : ℕ) : (2 ^ s - 1).size = s := by
  cases s with
  | zero => simp
  | succ s =>
    apply le_antisymm
    · rw [Nat.size_le]
      have hpos : 0 < 2 ^ (s + 1) := Nat.two_pow_pos (s + 1)
      omega
    · have hlt : s < (2 ^ (s + 1) - 1).size := by
        rw [Nat.lt_size]
        have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
          rw [pow_succ, mul_two]
        have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        omega
      omega

/-- The entry bit-length bound increases when `r` or `s` increases. -/
theorem entryBitBound_mono {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    entryBitBound r₁ s₁ ≤ entryBitBound r₂ s₂ :=
  max_le_max le_rfl (Nat.mul_le_mul hr (Nat.add_le_add (Nat.size_le_size hr) hs))

/-- The evaluation bit-length bound increases when `L`, `r`, or `s` increases. -/
theorem evalBitBound_mono {L₁ L₂ r₁ r₂ s₁ s₂ : ℕ}
    (hL : L₁ ≤ L₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    evalBitBound L₁ r₁ s₁ ≤ evalBitBound L₂ r₂ s₂ :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.size_le_size hL) (Nat.mul_le_mul hr (Nat.size_le_size hr)))
    (Nat.mul_le_mul (Nat.add_le_add_right hr 1) hs)

/-- For `1 ≤ L`, the entry bit-length bound is less than or equal to the evaluation bit-length bound. -/
theorem entryBitBound_le_evalBitBound {L : ℕ} (hL : 1 ≤ L) (r s : ℕ) :
    entryBitBound r s ≤ evalBitBound L r s := by
  unfold entryBitBound evalBitBound
  refine max_le ?_ ?_
  · have hpos : 1 ≤ L.size := Nat.size_pos.mpr hL
    omega
  · rw [mul_add]
    have hmul : r * s ≤ (r + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ r)
    omega

/-- The bit length of `ViolationHeight.certificateBound r H` is less than or equal to `entryBitBound r H.size`. -/
theorem size_certificateBound_le (r H : ℕ) :
    (ViolationHeight.certificateBound r H).size ≤ entryBitBound r H.size := by
  unfold ViolationHeight.certificateBound entryBitBound
  cases r with
  | zero => simp
  | succ r =>
    have hr : 0 < r + 1 := Nat.succ_pos r
    refine le_trans ?_ (le_max_right 1 _)
    cases H with
    | zero =>
      simpa [Nat.size_zero] using size_factorial_le_of_pos hr
    | succ H =>
      have hmax : max 1 (H + 1) = H + 1 := max_eq_right (Nat.succ_le_succ (Nat.zero_le H))
      rw [hmax, mul_add]
      exact (size_mul_le _ _).trans
        (Nat.add_le_add (size_factorial_le_of_pos hr) (size_pow_le_of_pos (H + 1) hr))

/-- The bit length of `L * H * ViolationHeight.certificateBound r H` is less than or equal to `evalBitBound L r H.size`. -/
theorem size_mul_mul_certificateBound_le (L r H : ℕ) :
    (L * H * ViolationHeight.certificateBound r H).size ≤ evalBitBound L r H.size := by
  unfold ViolationHeight.certificateBound evalBitBound
  cases H with
  | zero => simp
  | succ H =>
    have hmax : max 1 (H + 1) = H + 1 := max_eq_right (Nat.succ_le_succ (Nat.zero_le H))
    rw [hmax]
    have hrew :
        L * (H + 1) * (r.factorial * (H + 1) ^ r) = L * r.factorial * (H + 1) ^ (r + 1) := by
      rw [pow_succ']
      ring
    rw [hrew]
    cases r with
    | zero =>
      simp only [Nat.factorial_zero, mul_one, pow_one, Nat.zero_mul, add_zero, zero_add, one_mul]
      exact size_mul_le L (H + 1)
    | succ r =>
      have hr : 0 < r + 1 := Nat.succ_pos r
      have hr1 : 0 < r + 2 := Nat.succ_pos (r + 1)
      calc
        (L * (r + 1).factorial * (H + 1) ^ (r + 2)).size
            ≤ (L * (r + 1).factorial).size + ((H + 1) ^ (r + 2)).size := size_mul_le _ _
        _ ≤ (L.size + (r + 1).factorial.size) + (r + 2) * (H + 1).size :=
          Nat.add_le_add (size_mul_le _ _) (size_pow_le_of_pos (H + 1) hr1)
        _ ≤ L.size + (r + 1) * (r + 1).size + (r + 2) * (H + 1).size :=
          Nat.add_le_add_right (Nat.add_le_add_left (size_factorial_le_of_pos hr) _) _

/-- A partial sum of bounded integer products has `natAbs` less than or equal to `S.card * H * B`. -/
theorem natAbs_sum_mul_le {ι : Type*} (S : Finset ι) (u v : ι → ℤ) (H B : ℕ)
    (hu : ∀ i ∈ S, (u i).natAbs ≤ H)
    (hv : ∀ i ∈ S, (v i).natAbs ≤ B) :
    (∑ i ∈ S, u i * v i).natAbs ≤ S.card * H * B := by
  have habs : |∑ i ∈ S, u i * v i| ≤ ((S.card * H * B : ℕ) : ℤ) := by
    calc
      |∑ i ∈ S, u i * v i| ≤ ∑ i ∈ S, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, ((H * B : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_mul]
        exact_mod_cast Nat.mul_le_mul (hu i hi) (hv i hi)
      _ = ((S.card * H * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habs)

private lemma natAbs_le_of_abs_le {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) : x.natAbs ≤ H :=
  Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hx)

private lemma abs_le_pow_two_sub_one_of_size_le {x : ℤ} {s : ℕ} (hx : x.natAbs.size ≤ s) :
    |x| ≤ ((2 ^ s - 1 : ℕ) : ℤ) := by
  have hlt : x.natAbs < 2 ^ s := Nat.size_le.mp hx
  have hle : x.natAbs ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt hlt
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

private lemma size_sum_mul_le_evalBitBound {ι : Type*} (S : Finset ι) (u v : ι → ℤ) (L r H : ℕ)
    (hS : S.card ≤ L)
    (hu : ∀ i ∈ S, |u i| ≤ (H : ℤ))
    (hv : ∀ i ∈ S, (v i).natAbs ≤ ViolationHeight.certificateBound r H) :
    (∑ i ∈ S, u i * v i).natAbs.size ≤ evalBitBound L r H.size := by
  have h1 : (∑ i ∈ S, u i * v i).natAbs ≤ S.card * H * ViolationHeight.certificateBound r H :=
    natAbs_sum_mul_le S u v H (ViolationHeight.certificateBound r H)
      (fun i hi => natAbs_le_of_abs_le (hu i hi)) hv
  have h2 : S.card * H * ViolationHeight.certificateBound r H ≤
      L * H * ViolationHeight.certificateBound r H :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
  exact (Nat.size_le_size (h1.trans h2)).trans (size_mul_mul_certificateBound_le L r H)

private lemma size_add_sum_mul_le_evalBitBound {ι : Type*} (S : Finset ι)
    (b c0 : ℤ) (u v : ι → ℤ) (L r H : ℕ)
    (hS : S.card + 1 ≤ L)
    (hc0 : |c0| ≤ (H : ℤ))
    (hb : b.natAbs ≤ ViolationHeight.certificateBound r H)
    (hu : ∀ i ∈ S, |u i| ≤ (H : ℤ))
    (hv : ∀ i ∈ S, (v i).natAbs ≤ ViolationHeight.certificateBound r H) :
    (b * c0 + ∑ i ∈ S, u i * v i).natAbs.size ≤ evalBitBound L r H.size := by
  have hterm : (b * c0).natAbs ≤ H * ViolationHeight.certificateBound r H := by
    rw [Int.natAbs_mul, mul_comm]
    exact Nat.mul_le_mul (natAbs_le_of_abs_le hc0) hb
  have hsum : (∑ i ∈ S, u i * v i).natAbs ≤ S.card * H * ViolationHeight.certificateBound r H :=
    natAbs_sum_mul_le S u v H (ViolationHeight.certificateBound r H)
      (fun i hi => natAbs_le_of_abs_le (hu i hi)) hv
  have hadd : (b * c0 + ∑ i ∈ S, u i * v i).natAbs ≤
      (S.card + 1) * H * ViolationHeight.certificateBound r H := by
    calc
      (b * c0 + ∑ i ∈ S, u i * v i).natAbs ≤ (b * c0).natAbs + (∑ i ∈ S, u i * v i).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ H * ViolationHeight.certificateBound r H +
            S.card * H * ViolationHeight.certificateBound r H := Nat.add_le_add hterm hsum
      _ = (S.card + 1) * H * ViolationHeight.certificateBound r H := by ring
  have hL : (S.card + 1) * H * ViolationHeight.certificateBound r H ≤
      L * H * ViolationHeight.certificateBound r H :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
  exact (Nat.size_le_size (hadd.trans hL)).trans (size_mul_mul_certificateBound_le L r H)

end BitSizeBounds

section IntegerSoundness

variable {m n k : Type*}

private lemma castIntVec_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℤ) (v : β → ℤ) :
    FarkasHeight.castIntVec (M *ᵥ v) =
      FarkasHeight.castIntMatrix M *ᵥ FarkasHeight.castIntVec v := by
  funext a
  simp [FarkasHeight.castIntVec, FarkasHeight.castIntMatrix, Matrix.mulVec, dotProduct]

private lemma castIntMatrix_transpose {α β : Type*} (M : Matrix α β ℤ) :
    FarkasHeight.castIntMatrix Mᵀ = (FarkasHeight.castIntMatrix M)ᵀ := by
  ext a b
  rfl

private lemma castInt_dotProduct {α : Type*} [Fintype α] (u v : α → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℚ) = FarkasHeight.castIntVec u ⬝ᵥ FarkasHeight.castIntVec v := by
  simp [FarkasHeight.castIntVec, dotProduct]

/-- For positive integer `b`, the rational test on `(q / b, p / b)` holds if and only if
`p` is nonnegative and `b • c + Aᵀ *ᵥ q = D *ᵥ p`. -/
theorem checkImplication_div_eq_true_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (b : ℤ) (q : m → ℤ) (p : k → ℤ) (hb : 0 < b) :
    RationalFarkas.checkImplication
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        (fun a => (q a : ℚ) / (b : ℚ)) (fun j => (p j : ℚ) / (b : ℚ)) = true ↔
      (∀ j : k, 0 ≤ p j) ∧ b • c + Aᵀ *ᵥ q = D *ᵥ p := by
  rw [RationalFarkas.checkImplication_eq_true_iff]
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hbQ_ne : (b : ℚ) ≠ 0 := hbQ.ne'
  constructor
  · rintro ⟨hpQ, heqQ⟩
    refine ⟨fun j => ?_, ?_⟩
    · have hnn : (0 : ℚ) ≤ (p j : ℚ) := (div_nonneg_iff.mp (hpQ j)).elim
        (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hbQ))
      exact_mod_cast hnn
    · funext i
      have hi := congrFun heqQ i
      have hmul :
          ((FarkasHeight.castIntVec c +
              (FarkasHeight.castIntMatrix A)ᵀ *ᵥ fun a => (q a : ℚ) / (b : ℚ)) i) * (b : ℚ) =
            ((FarkasHeight.castIntMatrix D *ᵥ fun j => (p j : ℚ) / (b : ℚ)) i) * (b : ℚ) :=
        congrArg (· * (b : ℚ)) hi
      have hlhs :
          ((FarkasHeight.castIntVec c +
              (FarkasHeight.castIntMatrix A)ᵀ *ᵥ fun a => (q a : ℚ) / (b : ℚ)) i) * (b : ℚ) =
            (((b • c + Aᵀ *ᵥ q) i : ℤ) : ℚ) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, FarkasHeight.castIntVec, FarkasHeight.castIntMatrix,
          Matrix.map_apply, Finset.sum_mul, Int.cast_add, Int.cast_mul, Int.cast_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, div_mul_cancel₀ _ hbQ_ne]
      have hrhs :
          ((FarkasHeight.castIntMatrix D *ᵥ fun j => (p j : ℚ) / (b : ℚ)) i) * (b : ℚ) =
            (((D *ᵥ p) i : ℤ) : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, FarkasHeight.castIntMatrix, Matrix.map_apply,
          Finset.sum_mul, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, div_mul_cancel₀ _ hbQ_ne]
      rw [hlhs, hrhs] at hmul
      exact Int.cast_injective hmul
  · rintro ⟨hp, heq⟩
    refine ⟨fun j => div_nonneg (by exact_mod_cast hp j) hbQ.le, ?_⟩
    funext i
    apply mul_right_cancel₀ hbQ_ne
    have hlhs :
        ((FarkasHeight.castIntVec c +
            (FarkasHeight.castIntMatrix A)ᵀ *ᵥ fun a => (q a : ℚ) / (b : ℚ)) i) * (b : ℚ) =
          (((b • c + Aᵀ *ᵥ q) i : ℤ) : ℚ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, FarkasHeight.castIntVec, FarkasHeight.castIntMatrix,
        Matrix.map_apply, Finset.sum_mul, Int.cast_add, Int.cast_mul, Int.cast_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, div_mul_cancel₀ _ hbQ_ne]
    have hrhs :
        ((FarkasHeight.castIntMatrix D *ᵥ fun j => (p j : ℚ) / (b : ℚ)) i) * (b : ℚ) =
          (((D *ᵥ p) i : ℤ) : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, FarkasHeight.castIntMatrix, Matrix.map_apply,
        Finset.sum_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hbQ_ne]
    rw [hlhs, hrhs, congrFun heq i]

/-- The rational violation test on an integer vector `z` holds if and only if
`A *ᵥ z = 0`, `0 ≤ (Dᵀ *ᵥ z) j`, and `c ⬝ᵥ z < 0`. -/
theorem checkViolation_castIntVec_eq_true_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (z : n → ℤ) :
    RationalFarkas.checkViolation
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        (FarkasHeight.castIntVec z) = true ↔
      A *ᵥ z = 0 ∧ (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧ c ⬝ᵥ z < 0 := by
  rw [RationalFarkas.checkViolation_eq_true_iff]
  constructor
  · rintro ⟨hkerQ, hconeQ, hnegQ⟩
    refine ⟨?_, ?_, ?_⟩
    · funext a
      apply Int.cast_injective (α := ℚ)
      have ha := congrFun hkerQ a
      rw [← castIntVec_mulVec] at ha
      simpa [FarkasHeight.castIntVec] using ha
    · intro j
      have hj := hconeQ j
      rw [← castIntMatrix_transpose, ← castIntVec_mulVec] at hj
      unfold FarkasHeight.castIntVec at hj
      exact_mod_cast hj
    · rw [← castInt_dotProduct] at hnegQ
      exact_mod_cast hnegQ
  · rintro ⟨hker, hcone, hneg⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← castIntVec_mulVec, hker]
      funext a
      simp [FarkasHeight.castIntVec]
    · intro j
      rw [← castIntMatrix_transpose, ← castIntVec_mulVec]
      unfold FarkasHeight.castIntVec
      exact_mod_cast hcone j
    · rw [← castInt_dotProduct]
      exact_mod_cast hneg

/-- An integer implication witness `(b, q, p)` proves `RationalFarkas.RealImplies` for integer data. -/
theorem realImplies_of_int_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (b : ℤ) (q : m → ℤ) (p : k → ℤ)
    (hb : 0 < b)
    (hp : ∀ j : k, 0 ≤ p j)
    (heq : b • c + Aᵀ *ᵥ q = D *ᵥ p) :
    RationalFarkas.RealImplies
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
      (FarkasHeight.castIntMatrix D) :=
  RationalFarkas.checkImplication_sound _ _ _ _ _
    ((checkImplication_div_eq_true_iff A c D b q p hb).mpr ⟨hp, heq⟩)

/-- An integer violation vector `z` disproves `RationalFarkas.RealImplies` for integer data. -/
theorem not_realImplies_of_int_violation [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (z : n → ℤ)
    (hker : A *ᵥ z = 0)
    (hcone : ∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j)
    (hneg : c ⬝ᵥ z < 0) :
    ¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) :=
  RationalFarkas.checkViolation_sound _ _ _ _
    ((checkViolation_castIntVec_eq_true_iff A c D z).mpr ⟨hker, hcone, hneg⟩)

end IntegerSoundness

section IntegerDichotomy

variable {m n k : Type*}

/-- Integer-arithmetic and bit-size dichotomy for integer data with magnitude less than or equal to `H`.
This theorem is a corollary of `ViolationHeight.exists_bounded_checkCertificate`.
Each outcome gives integer equations and inequalities.
The same `Nat.size` bounds apply to entries, dot products and subset sums. -/
theorem integer_farkas_dichotomy_of_height
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    let ρ : ℕ :=
      (OrbitSparsity.stackedMatrix
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank
    let L : ℕ := dimFactor m n k
    (RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ (b : ℤ) (q : m → ℤ) (p : k → ℤ),
        0 < b ∧
        (∀ j : k, 0 ≤ p j) ∧
        b • c + Aᵀ *ᵥ q = D *ᵥ p ∧
        b.natAbs ≤ ViolationHeight.certificateBound ρ H ∧
        (∀ a : m, (q a).natAbs ≤ ViolationHeight.certificateBound ρ H) ∧
        (∀ j : k, (p j).natAbs ≤ ViolationHeight.certificateBound ρ H) ∧
        b.natAbs.size ≤ entryBitBound ρ H.size ∧
        (∀ a : m, (q a).natAbs.size ≤ entryBitBound ρ H.size) ∧
        (∀ j : k, (p j).natAbs.size ≤ entryBitBound ρ H.size) ∧
        b.natAbs.size ≤ entryBitBound (Fintype.card n) H.size ∧
        (∀ a : m, (q a).natAbs.size ≤ entryBitBound (Fintype.card n) H.size) ∧
        (∀ j : k, (p j).natAbs.size ≤ entryBitBound (Fintype.card n) H.size) ∧
        (∀ i : n, (b * c i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ i : n, ((Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ i : n, ((b • c + Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ i : n, ((D *ᵥ p) i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ (i : n) (S : Finset m), (∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ (i : n) (S : Finset m),
          (b * c i + ∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ (i : n) (T : Finset k),
          (∑ j ∈ T, D i j * p j).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ i : n, (b * c i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ i : n, ((Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ i : n, ((b • c + Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ i : n, ((D *ᵥ p) i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ (i : n) (S : Finset m),
          (∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ (i : n) (S : Finset m),
          (b * c i + ∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ (i : n) (T : Finset k),
          (∑ j ∈ T, D i j * p j).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size)) ∨
    (¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ z : n → ℤ,
        A *ᵥ z = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
        c ⬝ᵥ z < 0 ∧
        (∀ i : n, (z i).natAbs ≤ ViolationHeight.certificateBound ρ H) ∧
        (∀ i : n, (z i).natAbs.size ≤ entryBitBound ρ H.size) ∧
        (∀ i : n, (z i).natAbs.size ≤ entryBitBound (Fintype.card n) H.size) ∧
        (∀ a : m, ((A *ᵥ z) a).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ j : k, ((Dᵀ *ᵥ z) j).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (c ⬝ᵥ z).natAbs.size ≤ evalBitBound L ρ H.size ∧
        (∀ (a : m) (S : Finset n), (∑ i ∈ S, A a i * z i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ (j : k) (S : Finset n), (∑ i ∈ S, D i j * z i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ (S : Finset n), (∑ i ∈ S, c i * z i).natAbs.size ≤ evalBitBound L ρ H.size) ∧
        (∀ a : m, ((A *ᵥ z) a).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ j : k, ((Dᵀ *ᵥ z) j).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (c ⬝ᵥ z).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size ∧
        (∀ (a : m) (S : Finset n),
          (∑ i ∈ S, A a i * z i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ (j : k) (S : Finset n),
          (∑ i ∈ S, D i j * z i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size) ∧
        (∀ (S : Finset n),
          (∑ i ∈ S, c i * z i).natAbs.size ≤ evalBitBound L (Fintype.card n) H.size)) := by
  dsimp only
  set ρ : ℕ :=
    (OrbitSparsity.stackedMatrix
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank
  set L : ℕ := dimFactor m n k
  have hρ_le_n : ρ ≤ Fintype.card n := Matrix.rank_le_card_width _
  have hentry_mono : entryBitBound ρ H.size ≤ entryBitBound (Fintype.card n) H.size :=
    entryBitBound_mono hρ_le_n le_rfl
  have heval_mono : evalBitBound L ρ H.size ≤ evalBitBound L (Fintype.card n) H.size :=
    evalBitBound_mono le_rfl hρ_le_n le_rfl
  have hL_m1 : Fintype.card m + 1 ≤ L := le_max_left _ _
  have hL_m : Fintype.card m ≤ L := le_trans (Nat.le_succ _) hL_m1
  have hL_n : Fintype.card n ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_k : Fintype.card k ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL_one : 1 ≤ L := one_le_dimFactor m n k
  obtain ⟨cert, hcert, hbd_rk, _, hsem⟩ :=
    ViolationHeight.exists_bounded_checkCertificate A c D H hA hc hD
  cases cert with
  | implies y w =>
    left
    rcases hbd_rk with ⟨b₀, q, p₀, hb₀_pos, hb₀_le, hq_le, hp₀_le, hy_eq, hw_eq⟩
    let b : ℤ := (b₀ : ℤ)
    let p : k → ℤ := fun j => (p₀ j : ℤ)
    have hb_pos : 0 < b := Int.ofNat_pos.mpr hb₀_pos
    have hb_natAbs : b.natAbs ≤ ViolationHeight.certificateBound ρ H := by
      simpa [b] using hb₀_le
    have hp_natAbs : ∀ j : k, (p j).natAbs ≤ ViolationHeight.certificateBound ρ H := by
      intro j
      simpa [p] using hp₀_le j
    have hy_fun : y = fun a => (q a : ℚ) / (b : ℚ) := by
      funext a
      simpa [b] using hy_eq a
    have hw_fun : w = fun j => (p j : ℚ) / (b : ℚ) := by
      funext j
      simpa [b, p] using hw_eq j
    have hcheck :
        RationalFarkas.checkImplication
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
          (fun a => (q a : ℚ) / (b : ℚ)) (fun j => (p j : ℚ) / (b : ℚ)) = true := by
      simpa [RationalFarkas.checkCertificate, hy_fun, hw_fun] using hcert
    obtain ⟨hp_nn, heq⟩ := (checkImplication_div_eq_true_iff A c D b q p hb_pos).mp hcheck
    have hb_size_rk : b.natAbs.size ≤ entryBitBound ρ H.size :=
      (Nat.size_le_size hb_natAbs).trans (size_certificateBound_le ρ H)
    have hq_size_rk : ∀ a : m, (q a).natAbs.size ≤ entryBitBound ρ H.size := fun a =>
      (Nat.size_le_size (hq_le a)).trans (size_certificateBound_le ρ H)
    have hp_size_rk : ∀ j : k, (p j).natAbs.size ≤ entryBitBound ρ H.size := fun j =>
      (Nat.size_le_size (hp_natAbs j)).trans (size_certificateBound_le ρ H)
    have hbc_rk : ∀ i : n, (b * c i).natAbs.size ≤ evalBitBound L ρ H.size := by
      intro i
      have h1 : (b * c i).natAbs ≤ L * H * ViolationHeight.certificateBound ρ H := by
        rw [Int.natAbs_mul, mul_comm]
        calc
          (c i).natAbs * b.natAbs ≤ H * ViolationHeight.certificateBound ρ H :=
            Nat.mul_le_mul (natAbs_le_of_abs_le (hc i)) hb_natAbs
          _ = 1 * H * ViolationHeight.certificateBound ρ H := by ring
          _ ≤ L * H * ViolationHeight.certificateBound ρ H :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL_one)
      exact (Nat.size_le_size h1).trans (size_mul_mul_certificateBound_le L ρ H)
    have hAq_part_rk :
        ∀ (i : n) (S : Finset m), (∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun i S =>
        size_sum_mul_le_evalBitBound S (fun a => A a i) q L ρ H
          ((Finset.card_le_univ S).trans hL_m) (fun a _ => hA a i) (fun a _ => hq_le a)
    have hAq_rk : ∀ i : n, ((Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L ρ H.size := fun i => by
      simpa [Matrix.mulVec, dotProduct] using hAq_part_rk i Finset.univ
    have hlhs_part_rk :
        ∀ (i : n) (S : Finset m),
          (b * c i + ∑ a ∈ S, A a i * q a).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun i S =>
        size_add_sum_mul_le_evalBitBound S b (c i) (fun a => A a i) q L ρ H
          ((Nat.add_le_add_right (Finset.card_le_univ S) 1).trans hL_m1)
          (hc i) hb_natAbs (fun a _ => hA a i) (fun a _ => hq_le a)
    have hlhs_rk : ∀ i : n, ((b • c + Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun i => by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using
          hlhs_part_rk i Finset.univ
    have hDp_part_rk :
        ∀ (i : n) (T : Finset k), (∑ j ∈ T, D i j * p j).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun i T =>
        size_sum_mul_le_evalBitBound T (fun j => D i j) p L ρ H
          ((Finset.card_le_univ T).trans hL_k) (fun j _ => hD i j) (fun j _ => hp_natAbs j)
    have hDp_rk : ∀ i : n, ((D *ᵥ p) i).natAbs.size ≤ evalBitBound L ρ H.size := fun i => by
      simpa [Matrix.mulVec, dotProduct] using hDp_part_rk i Finset.univ
    exact ⟨hsem, b, q, p, hb_pos, hp_nn, heq,
      hb_natAbs, hq_le, hp_natAbs,
      hb_size_rk, hq_size_rk, hp_size_rk,
      hb_size_rk.trans hentry_mono,
      fun a => (hq_size_rk a).trans hentry_mono,
      fun j => (hp_size_rk j).trans hentry_mono,
      hbc_rk, hAq_rk, hlhs_rk, hDp_rk, hAq_part_rk, hlhs_part_rk, hDp_part_rk,
      fun i => (hbc_rk i).trans heval_mono,
      fun i => (hAq_rk i).trans heval_mono,
      fun i => (hlhs_rk i).trans heval_mono,
      fun i => (hDp_rk i).trans heval_mono,
      fun i S => (hAq_part_rk i S).trans heval_mono,
      fun i S => (hlhs_part_rk i S).trans heval_mono,
      fun i T => (hDp_part_rk i T).trans heval_mono⟩
  | violates x =>
    right
    rcases hbd_rk with ⟨z, rfl, hz_le⟩
    obtain ⟨hker, hcone, hneg⟩ :=
      (checkViolation_castIntVec_eq_true_iff A c D z).mp hcert
    have hz_size_rk : ∀ i : n, (z i).natAbs.size ≤ entryBitBound ρ H.size := fun i =>
      (Nat.size_le_size (hz_le i)).trans (size_certificateBound_le ρ H)
    have hAz_part_rk :
        ∀ (a : m) (S : Finset n), (∑ i ∈ S, A a i * z i).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun a S =>
        size_sum_mul_le_evalBitBound S (fun i => A a i) z L ρ H
          ((Finset.card_le_univ S).trans hL_n) (fun i _ => hA a i) (fun i _ => hz_le i)
    have hAz_rk : ∀ a : m, ((A *ᵥ z) a).natAbs.size ≤ evalBitBound L ρ H.size := fun a => by
      simpa [Matrix.mulVec, dotProduct] using hAz_part_rk a Finset.univ
    have hDz_part_rk :
        ∀ (j : k) (S : Finset n), (∑ i ∈ S, D i j * z i).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun j S =>
        size_sum_mul_le_evalBitBound S (fun i => D i j) z L ρ H
          ((Finset.card_le_univ S).trans hL_n) (fun i _ => hD i j) (fun i _ => hz_le i)
    have hDz_rk : ∀ j : k, ((Dᵀ *ᵥ z) j).natAbs.size ≤ evalBitBound L ρ H.size := fun j => by
      simpa [Matrix.mulVec, dotProduct] using hDz_part_rk j Finset.univ
    have hcz_part_rk :
        ∀ (S : Finset n), (∑ i ∈ S, c i * z i).natAbs.size ≤ evalBitBound L ρ H.size :=
      fun S =>
        size_sum_mul_le_evalBitBound S c z L ρ H
          ((Finset.card_le_univ S).trans hL_n) (fun i _ => hc i) (fun i _ => hz_le i)
    have hcz_rk : (c ⬝ᵥ z).natAbs.size ≤ evalBitBound L ρ H.size := by
      simpa [dotProduct] using hcz_part_rk Finset.univ
    exact ⟨hsem, z, hker, hcone, hneg, hz_le, hz_size_rk,
      fun i => (hz_size_rk i).trans hentry_mono,
      hAz_rk, hDz_rk, hcz_rk, hAz_part_rk, hDz_part_rk, hcz_part_rk,
      fun a => (hAz_rk a).trans heval_mono,
      fun j => (hDz_rk j).trans heval_mono,
      hcz_rk.trans heval_mono,
      fun a S => (hAz_part_rk a S).trans heval_mono,
      fun j S => (hDz_part_rk j S).trans heval_mono,
      fun S => (hcz_part_rk S).trans heval_mono⟩

/-- Integer-arithmetic and bit-size dichotomy for integer data with bit length less than or equal to `s`.
Each witness entry has bit length less than or equal to `entryBitBound (Fintype.card n) s`.
Each dot product and subset sum has bit length less than or equal to
`evalBitBound (dimFactor m n k) (Fintype.card n) s`. -/
theorem integer_farkas_dichotomy
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (s : ℕ)
    (hA : ∀ a i, (A a i).natAbs.size ≤ s)
    (hc : ∀ i, (c i).natAbs.size ≤ s)
    (hD : ∀ i j, (D i j).natAbs.size ≤ s) :
    let L : ℕ := dimFactor m n k
    let B : ℕ := entryBitBound (Fintype.card n) s
    let E : ℕ := evalBitBound L (Fintype.card n) s
    (RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ (b : ℤ) (q : m → ℤ) (p : k → ℤ),
        0 < b ∧
        (∀ j : k, 0 ≤ p j) ∧
        b • c + Aᵀ *ᵥ q = D *ᵥ p ∧
        b.natAbs.size ≤ B ∧
        (∀ a : m, (q a).natAbs.size ≤ B) ∧
        (∀ j : k, (p j).natAbs.size ≤ B) ∧
        (∀ i : n, (b * c i).natAbs.size ≤ E) ∧
        (∀ i : n, ((Aᵀ *ᵥ q) i).natAbs.size ≤ E) ∧
        (∀ i : n, ((b • c + Aᵀ *ᵥ q) i).natAbs.size ≤ E) ∧
        (∀ i : n, ((D *ᵥ p) i).natAbs.size ≤ E) ∧
        (∀ (i : n) (S : Finset m), (∑ a ∈ S, A a i * q a).natAbs.size ≤ E) ∧
        (∀ (i : n) (S : Finset m), (b * c i + ∑ a ∈ S, A a i * q a).natAbs.size ≤ E) ∧
        (∀ (i : n) (T : Finset k), (∑ j ∈ T, D i j * p j).natAbs.size ≤ E)) ∨
    (¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ z : n → ℤ,
        A *ᵥ z = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
        c ⬝ᵥ z < 0 ∧
        (∀ i : n, (z i).natAbs.size ≤ B) ∧
        (∀ a : m, ((A *ᵥ z) a).natAbs.size ≤ E) ∧
        (∀ j : k, ((Dᵀ *ᵥ z) j).natAbs.size ≤ E) ∧
        (c ⬝ᵥ z).natAbs.size ≤ E ∧
        (∀ (a : m) (S : Finset n), (∑ i ∈ S, A a i * z i).natAbs.size ≤ E) ∧
        (∀ (j : k) (S : Finset n), (∑ i ∈ S, D i j * z i).natAbs.size ≤ E) ∧
        (∀ (S : Finset n), (∑ i ∈ S, c i * z i).natAbs.size ≤ E)) := by
  dsimp only
  let H : ℕ := 2 ^ s - 1
  have hH_size : H.size = s := size_pow_two_sub_one s
  have hA' : ∀ a i, |A a i| ≤ (H : ℤ) := fun a i => abs_le_pow_two_sub_one_of_size_le (hA a i)
  have hc' : ∀ i, |c i| ≤ (H : ℤ) := fun i => abs_le_pow_two_sub_one_of_size_le (hc i)
  have hD' : ∀ i j, |D i j| ≤ (H : ℤ) := fun i j => abs_le_pow_two_sub_one_of_size_le (hD i j)
  rcases integer_farkas_dichotomy_of_height A c D H hA' hc' hD' with
    ⟨himp, b, q, p, hb_pos, hp_nn, heq, _, _, _, _, _, _, hb_n, hq_n, hp_n,
      _, _, _, _, _, _, _, hbc_n, hAq_n, hlhs_n, hDp_n, hAq_p, hlhs_p, hDp_p⟩ |
    ⟨hfail, z, hker, hcone, hneg, _, _, hz_n, _, _, _, _, _, _,
      hAz_n, hDz_n, hcz_n, hAz_p, hDz_p, hcz_p⟩
  · left
    rw [hH_size] at hb_n hq_n hp_n hbc_n hAq_n hlhs_n hDp_n hAq_p hlhs_p hDp_p
    exact ⟨himp, b, q, p, hb_pos, hp_nn, heq, hb_n, hq_n, hp_n,
      hbc_n, hAq_n, hlhs_n, hDp_n, hAq_p, hlhs_p, hDp_p⟩
  · right
    rw [hH_size] at hz_n hAz_n hDz_n hcz_n hAz_p hDz_p hcz_p
    exact ⟨hfail, z, hker, hcone, hneg, hz_n, hAz_n, hDz_n, hcz_n, hAz_p, hDz_p, hcz_p⟩

/-- For integer data of at most `s` bits, `RationalFarkas.RealImplies` holds
if and only if a bounded integer witness `(b, q, p)` exists. -/
theorem realImplies_iff_exists_int_certificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (s : ℕ)
    (hA : ∀ a i, (A a i).natAbs.size ≤ s)
    (hc : ∀ i, (c i).natAbs.size ≤ s)
    (hD : ∀ i j, (D i j).natAbs.size ≤ s) :
    RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ↔
      ∃ (b : ℤ) (q : m → ℤ) (p : k → ℤ),
        0 < b ∧
        (∀ j : k, 0 ≤ p j) ∧
        b • c + Aᵀ *ᵥ q = D *ᵥ p ∧
        b.natAbs.size ≤ entryBitBound (Fintype.card n) s ∧
        (∀ a : m, (q a).natAbs.size ≤ entryBitBound (Fintype.card n) s) ∧
        (∀ j : k, (p j).natAbs.size ≤ entryBitBound (Fintype.card n) s) ∧
        (∀ i : n, ((Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s) ∧
        (∀ i : n,
          ((b • c + Aᵀ *ᵥ q) i).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s) ∧
        (∀ i : n, ((D *ᵥ p) i).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s) := by
  constructor
  · intro himp
    rcases integer_farkas_dichotomy A c D s hA hc hD with
      ⟨_, b, q, p, hb_pos, hp_nn, heq, hb_s, hq_s, hp_s, _, hAq_s, hlhs_s, hDp_s, _, _, _⟩ |
      ⟨hfail, _⟩
    · exact ⟨b, q, p, hb_pos, hp_nn, heq, hb_s, hq_s, hp_s, hAq_s, hlhs_s, hDp_s⟩
    · exact (hfail himp).elim
  · rintro ⟨b, q, p, hb_pos, hp_nn, heq, _, _, _, _, _, _⟩
    exact realImplies_of_int_certificate A c D b q p hb_pos hp_nn heq

/-- For integer data of at most `s` bits, `RationalFarkas.RealImplies` fails
if and only if a bounded integer vector `z` exists. -/
theorem not_realImplies_iff_exists_int_violation
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (s : ℕ)
    (hA : ∀ a i, (A a i).natAbs.size ≤ s)
    (hc : ∀ i, (c i).natAbs.size ≤ s)
    (hD : ∀ i j, (D i j).natAbs.size ≤ s) :
    ¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ↔
      ∃ z : n → ℤ,
        A *ᵥ z = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
        c ⬝ᵥ z < 0 ∧
        (∀ i : n, (z i).natAbs.size ≤ entryBitBound (Fintype.card n) s) ∧
        (∀ a : m, ((A *ᵥ z) a).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s) ∧
        (∀ j : k, ((Dᵀ *ᵥ z) j).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s) ∧
        (c ⬝ᵥ z).natAbs.size ≤ evalBitBound (dimFactor m n k) (Fintype.card n) s := by
  constructor
  · intro hfail
    rcases integer_farkas_dichotomy A c D s hA hc hD with
      ⟨himp, _⟩ |
      ⟨_, z, hker, hcone, hneg, hz_s, hAz_s, hDz_s, hcz_s, _, _, _⟩
    · exact (hfail himp).elim
    · exact ⟨z, hker, hcone, hneg, hz_s, hAz_s, hDz_s, hcz_s⟩
  · rintro ⟨z, hker, hcone, hneg, _, _, _, _⟩
    exact not_realImplies_of_int_violation A c D z hker hcone hneg

end IntegerDichotomy

end IntegerFarkas

#print axioms IntegerFarkas.size_mul_le
#print axioms IntegerFarkas.size_pow_le_of_pos
#print axioms IntegerFarkas.size_factorial_le_of_pos
#print axioms IntegerFarkas.size_pow_two_sub_one
#print axioms IntegerFarkas.entryBitBound_le_evalBitBound
#print axioms IntegerFarkas.size_certificateBound_le
#print axioms IntegerFarkas.size_mul_mul_certificateBound_le
#print axioms IntegerFarkas.natAbs_sum_mul_le
#print axioms IntegerFarkas.checkImplication_div_eq_true_iff
#print axioms IntegerFarkas.checkViolation_castIntVec_eq_true_iff
#print axioms IntegerFarkas.realImplies_of_int_certificate
#print axioms IntegerFarkas.not_realImplies_of_int_violation
#print axioms IntegerFarkas.integer_farkas_dichotomy_of_height
#print axioms IntegerFarkas.integer_farkas_dichotomy
#print axioms IntegerFarkas.realImplies_iff_exists_int_certificate
#print axioms IntegerFarkas.not_realImplies_iff_exists_int_violation
