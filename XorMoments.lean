import XorCharacters

/-!
Local character means agree when the XOR equations expand.
-/

namespace XorMoments

open Finset XorCharacters
open scoped symmDiff

noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The variable boundary of a set of XOR equations. -/
def boundary (row : I → Finset V) (S : Finset I) : Finset V :=
  ofBoolRing (∑ i ∈ S, toBoolRing (row i))

/-- The sign product of a set of XOR equations. -/
def signProduct (sign : I → ℝ) (S : Finset I) : ℝ :=
  ∏ i ∈ S, sign i

omit [Fintype I] in
private theorem sum_symmDiff_of_add_self_zero {G : Type*} [AddCommMonoid G]
    (f : I → G) (hzero : ∀ i, f i + f i = 0) (S T : Finset I) :
    (∑ i ∈ S ∆ T, f i) = (∑ i ∈ S, f i) + ∑ i ∈ T, f i := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
      have hset : (∅ : Finset I) ∆ T = T := by
        ext i
        simp [Finset.mem_symmDiff]
      simp [hset]
  | @insert a S ha ih =>
      by_cases hat : a ∈ T
      · have hset : insert a S ∆ T = S ∆ T.erase a := by
          ext i
          by_cases hia : i = a
          · subst i
            simp [ha, hat, Finset.mem_symmDiff]
          · simp [Finset.mem_symmDiff, hia]
        rw [hset, ih (T.erase a), sum_insert ha, ← sum_erase_add _ _ hat]
        symm
        calc
          f a + (∑ x ∈ S, f x) + ((∑ x ∈ T.erase a, f x) + f a) =
              ((∑ x ∈ S, f x) + ∑ x ∈ T.erase a, f x) + (f a + f a) := by abel
          _ = (∑ x ∈ S, f x) + ∑ x ∈ T.erase a, f x := by rw [hzero]; simp
      · have hset : insert a S ∆ T = insert a (S ∆ T) := by
          ext i
          by_cases hia : i = a
          · subst i
            simp [ha, hat, Finset.mem_symmDiff]
          · simp [Finset.mem_symmDiff, hia]
        have hnot : a ∉ S ∆ T := by simp [Finset.mem_symmDiff, ha, hat]
        rw [hset, sum_insert hnot, sum_insert ha, ih]
        abel

omit [Fintype I] in
/-- Boundaries add by symmetric difference. -/
theorem boundary_symmDiff (row : I → Finset V) (S T : Finset I) :
    boundary row (S ∆ T) = boundary row S ∆ boundary row T := by
  unfold boundary
  rw [sum_symmDiff_of_add_self_zero (fun i => toBoolRing (row i))
    (fun i => BooleanRing.add_self _)]
  exact ofBoolRing_add _ _

omit [Fintype I] in
/-- Sign products multiply by symmetric difference. -/
theorem signProduct_symmDiff (sign : I → ℝ) (hsign : ∀ i, sign i * sign i = 1)
    (S T : Finset I) :
    signProduct sign (S ∆ T) = signProduct sign S * signProduct sign T :=
  XorCharacters.prod_symmDiff_of_sq_one sign hsign S T

/-- Each small set has at most two rows per boundary variable on average. -/
def Expands (d : ℕ) (row : I → Finset V) : Prop :=
  ∀ S : Finset I, S.card ≤ 8 * d → S.card ≤ 2 * (boundary row S).card

omit [Fintype I] in
private theorem symmDiff_card_le (S T : Finset I) : (S ∆ T).card ≤ S.card + T.card := by
  apply (card_le_card ?_).trans (card_union_le S T)
  intro i hi
  simp only [Finset.mem_symmDiff] at hi
  rcases hi with hi | hi
  · exact mem_union_left _ hi.1
  · exact mem_union_right _ hi.1

omit [Fintype I] in
/-- Expansion makes each short boundary representation unique. -/
theorem representation_unique {d : ℕ} {row : I → Finset V} (hexpand : Expands d row)
    {A : Finset V} {S T : Finset I}
    (hS : S.card ≤ 4 * d) (hT : T.card ≤ 4 * d)
    (hSA : boundary row S = A) (hTA : boundary row T = A) : S = T := by
  have hcard : (S ∆ T).card ≤ 8 * d :=
    (symmDiff_card_le S T).trans (by omega)
  have hboundary : boundary row (S ∆ T) = ∅ := by
    rw [boundary_symmDiff, hSA, hTA]
    exact symmDiff_self A
  have hzero : (S ∆ T).card = 0 := by
    have h := hexpand (S ∆ T) hcard
    rw [hboundary] at h
    simpa using h
  exact Finset.symmDiff_eq_empty.mp (card_eq_zero.mp hzero)

/-- A character support has a short equation representation. -/
def Represented (d : ℕ) (row : I → Finset V) (A : Finset V) : Prop :=
  ∃ S : Finset I, S.card ≤ 4 * d ∧ boundary row S = A

/-- The local mean of a spin character. -/
def mean (d : ℕ) (row : I → Finset V) (sign : I → ℝ) (A : Finset V) : ℝ :=
  by
    classical
    exact if h : Represented d row A then signProduct sign h.choose else 0

omit [Fintype I] in
theorem mean_of_representation {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) {A : Finset V} {S : Finset I}
    (hS : S.card ≤ 4 * d) (hboundary : boundary row S = A) :
    mean d row sign A = signProduct sign S := by
  classical
  rw [mean]
  split_ifs with h
  · congr 1
    exact representation_unique hexpand h.choose_spec.1 hS h.choose_spec.2 hboundary
  · exact absurd ⟨S, hS, hboundary⟩ h

omit [Fintype I] in
/-- Each equation character has its specified sign. -/
theorem mean_row {d : ℕ} (hd : 1 ≤ d) {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (i : I) :
    mean d row sign (row i) = sign i := by
  have hb : boundary row {i} = row i := by simp [boundary]
  rw [mean_of_representation hexpand (S := {i}) (by simp; omega) hb]
  simp [signProduct]

/-- The normalized Fourier coefficient of one character. -/
def fourierCoeff (A : Finset V) : ((V → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => Finset.expect Finset.univ fun ω : V → Bool => character A ω * f ω
  map_add' := by
    intro f g
    simp [Finset.expect, mul_add, sum_add_distrib, smul_add]
  map_smul' := by
    intro c f
    simp only [Finset.expect, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ x, character A x * (c * f x)) = c * ∑ x, character A x * f x by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring]
    simp only [RingHom.id_apply]
    change (↑(#(Finset.univ : Finset (V → Bool))) : ℚ≥0)⁻¹ •
        (c * ∑ x, character A x * f x) =
      c * ((↑(#(Finset.univ : Finset (V → Bool))) : ℚ≥0)⁻¹ •
        ∑ x, character A x * f x)
    have h := smul_comm ((↑(#(Finset.univ : Finset (V → Bool))) : ℚ≥0)⁻¹) c
      (∑ x, character A x * f x)
    simp only [smul_eq_mul] at h
    exact h

theorem fourierCoeff_character (A B : Finset V) :
    fourierCoeff A (character B) = if A = B then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole (addCharacter A) (addCharacter B)
  rw [RCLike.wInner_cWeight_eq_expect] at h
  simpa [fourierCoeff, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    addCharacter_injective.eq_iff, mul_comm] using h

/-- The Fourier functional specified by the local character means. -/
def functional (d : ℕ) (row : I → Finset V) (sign : I → ℝ) :
    ((V → Bool) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ A : Finset V, mean d row sign A • fourierCoeff A

omit [Fintype I] [DecidableEq I] in
/-- The Fourier functional has the specified value on each character. -/
theorem functional_character (d : ℕ) (row : I → Finset V) (sign : I → ℝ)
    (A : Finset V) :
    functional d row sign (character A) = mean d row sign A := by
  unfold functional
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, fourierCoeff_character]
  rw [Fintype.sum_eq_single A]
  · simp
  · intro B hBA
    simp [hBA]

/-- Positivity of the local character kernel. -/
def KernelPositive (d : ℕ) (row : I → Finset V) (sign : I → ℝ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Finset V),
    (∀ i, (A i).card ≤ d) →
    0 ≤ ∑ i, ∑ j, c i * c j * mean d row sign (A i ∆ A j)

omit [Fintype I] [DecidableEq I] in
/-- Kernel positivity gives square positivity on all degree-`d` functions. -/
theorem functional_square_nonneg {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hkernel : KernelPositive d row sign)
    (f : (V → Bool) → ℝ) (hf : f ∈ degreeSpace d) :
    0 ≤ functional d row sign (f ^ 2) := by
  obtain ⟨n, c, A, hA, rfl⟩ := exists_expansion hf
  have hmul (i j : Fin n) :
      character (A i) * character (A j) = character (A i ∆ A j) :=
    (character_symmDiff (A i) (A j)).symm
  rw [pow_two]
  rw [show (∑ i : Fin n, c i • character (A i)) *
      (∑ i : Fin n, c i • character (A i)) =
      ∑ i : Fin n, ∑ j : Fin n, (c i * c j) • character (A i ∆ A j) by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hmul]
    simp only [Pi.mul_apply]
    ring]
  simp only [map_sum, LinearMapClass.map_smul, smul_eq_mul, functional_character]
  exact hkernel n c A hA

omit [Fintype I] in
/-- The XOR functional is normalized. -/
theorem functional_one (d : ℕ) (row : I → Finset V) (sign : I → ℝ)
    (hexpand : Expands d row) :
    functional d row sign 1 = 1 := by
  rw [← character_empty, functional_character]
  rw [mean_of_representation hexpand (S := ∅) (by simp) (by simp [boundary])]
  simp [signProduct]

#print axioms representation_unique
#print axioms mean_of_representation
#print axioms mean_row
#print axioms functional_character
#print axioms functional_square_nonneg

end

end XorMoments
