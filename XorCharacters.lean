import PathSplitSquares
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Spin characters give a graded algebra on Boolean assignments.
-/

namespace XorCharacters

open Finset
open scoped symmDiff

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real spin of one Boolean value. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem spin_false : spin false = 1 := rfl

@[simp] theorem spin_true : spin true = -1 := rfl

theorem spin_sq (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num

theorem spin_add (a b : Bool) : spin (a + b) = spin a * spin b := by
  change spin (Bool.xor a b) = spin a * spin b
  cases a <;> cases b <;>
    simp [Bool.false_xor, Bool.xor_false, Bool.true_xor, spin]

/-- The spin character indexed by a set of variables. -/
def character (A : Finset V) : (V → Bool) → ℝ :=
  fun ω => ∏ v ∈ A, spin (ω v)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem character_empty : character (∅ : Finset V) = 1 := by
  funext ω
  simp [character]

omit [Fintype V] in
theorem prod_symmDiff_of_sq_one
    (f : V → ℝ) (hsq : ∀ v, f v * f v = 1) (A B : Finset V) :
    (∏ v ∈ A ∆ B, f v) = (∏ v ∈ A, f v) * ∏ v ∈ B, f v := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
      have hset : (∅ : Finset V) ∆ B = B := by
        ext v
        simp [Finset.mem_symmDiff]
      rw [hset]
      simp
  | @insert a A ha ih =>
      by_cases hab : a ∈ B
      · have hset : insert a A ∆ B = A ∆ B.erase a := by
          ext v
          by_cases hva : v = a
          · subst v
            simp [ha, hab, Finset.mem_symmDiff]
          · simp [Finset.mem_symmDiff, hva]
        rw [hset, ih (B.erase a), prod_insert ha, ← mul_prod_erase B f hab]
        symm
        calc
          (f a * ∏ x ∈ A, f x) * (f a * ∏ x ∈ B.erase a, f x) =
              (f a * f a) * ((∏ x ∈ A, f x) * ∏ x ∈ B.erase a, f x) := by ring
          _ = (∏ x ∈ A, f x) * ∏ x ∈ B.erase a, f x := by rw [hsq]; simp
      · have hset : insert a A ∆ B = insert a (A ∆ B) := by
          ext v
          by_cases hva : v = a
          · subst v
            simp [ha, hab, Finset.mem_symmDiff]
          · simp [Finset.mem_symmDiff, hva]
        have hnot : a ∉ A ∆ B := by simp [Finset.mem_symmDiff, ha, hab]
        rw [hset, prod_insert hnot, prod_insert ha, ih]
        ring

omit [Fintype V] in
/-- Multiplication of characters is symmetric difference of their supports. -/
theorem character_symmDiff (A B : Finset V) :
    character (A ∆ B) = character A * character B := by
  funext ω
  exact prod_symmDiff_of_sq_one (fun v => spin (ω v)) (fun v => spin_sq (ω v)) A B

/-- A spin character as an additive character on Boolean assignments. -/
def addCharacter (A : Finset V) : AddChar (V → Bool) ℝ where
  toFun := character A
  map_zero_eq_one' := by
    change (∏ _v ∈ A, spin false) = 1
    simp
  map_add_eq_mul' := by
    intro a b
    simp only [character, Pi.add_apply, spin_add]
    rw [prod_mul_distrib]

private def singleAssignment (v : V) : V → Bool := fun w => decide (w = v)

omit [Fintype V] in
private theorem character_singleAssignment (A : Finset V) (v : V) :
    character A (singleAssignment v) = if v ∈ A then -1 else 1 := by
  unfold character singleAssignment
  by_cases hv : v ∈ A
  · rw [← prod_erase_mul A (fun w => spin (decide (w = v))) hv]
    simp only [decide_true, spin_true]
    have hrest : (∏ w ∈ A.erase v, spin (decide (w = v))) = 1 := by
      apply prod_eq_one
      intro w hw
      have hwv : w ≠ v := by
        exact fun h => not_mem_erase v A (h ▸ hw)
      simp [hwv]
    simp [hv, hrest]
  · have hall : ∀ w ∈ A, spin (decide (w = v)) = 1 := by
      intro w hw
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      simp [hwv]
    simp [hv, prod_eq_one hall]

omit [Fintype V] in
theorem addCharacter_injective : Function.Injective (addCharacter (V := V)) := by
  intro A B h
  apply Finset.ext
  intro v
  have hv := DFunLike.congr_fun h (singleAssignment v)
  change character A (singleAssignment v) = character B (singleAssignment v) at hv
  rw [character_singleAssignment, character_singleAssignment] at hv
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B
  · simp [ha, hb]
  · norm_num [ha, hb] at hv
  · norm_num [ha, hb] at hv
  · simp [ha, hb]

/-- Spin characters are linearly independent. -/
theorem character_linearIndependent :
    LinearIndependent ℝ (character : Finset V → (V → Bool) → ℝ) := by
  have h := (AddChar.linearIndependent (V → Bool) ℝ).comp
    (addCharacter : Finset V → AddChar (V → Bool) ℝ) addCharacter_injective
  simpa only [addCharacter] using h

/-- Characters of width at most `d` span the degree-`d` functions. -/
def degreeSpace (d : ℕ) : Submodule ℝ ((V → Bool) → ℝ) :=
  Submodule.span ℝ {f | ∃ A : Finset V, A.card ≤ d ∧ f = character A}

omit [Fintype V] [DecidableEq V] in
theorem character_mem_degreeSpace {A : Finset V} {d : ℕ} (hA : A.card ≤ d) :
    character A ∈ degreeSpace d :=
  Submodule.subset_span ⟨A, hA, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem degreeSpace_mono : Monotone (degreeSpace (V := V)) := by
  intro a b hab
  apply Submodule.span_mono
  rintro f ⟨A, hA, rfl⟩
  exact ⟨A, hA.trans hab, rfl⟩

/-- Each function on Boolean assignments has degree at most the number of variables. -/
theorem degreeSpace_card_eq_top : degreeSpace (V := V) (Fintype.card V) = ⊤ := by
  have hset : {f : (V → Bool) → ℝ | ∃ A : Finset V,
      A.card ≤ Fintype.card V ∧ f = character A} = Set.range character := by
    ext f
    constructor
    · rintro ⟨A, _, rfl⟩
      exact ⟨A, rfl⟩
    · rintro ⟨A, rfl⟩
      exact ⟨A, card_le_univ A, rfl⟩
  unfold degreeSpace
  rw [hset]
  apply character_linearIndependent.span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_congr (Equiv.Set.univ (Finset V))]

/-- A function depends only on the variables in `Q`. -/
def DependsOn (Q : Finset V) (f : (V → Bool) → ℝ) : Prop :=
  ∀ ω τ, (∀ v ∈ Q, ω v = τ v) → f ω = f τ

private def restrictAssignment (Q : Finset V) (ω : V → Bool) : Q → Bool :=
  fun v => ω v

private def extendAssignment (Q : Finset V) (ω : Q → Bool) : V → Bool :=
  fun v => if h : v ∈ Q then ω ⟨v, h⟩ else false

omit [Fintype V] in
private theorem character_restrict (Q : Finset V) (A : Finset Q) (ω : V → Bool) :
    character A (restrictAssignment Q ω) = character (A.image Subtype.val) ω := by
  unfold character restrictAssignment
  rw [Finset.prod_image]
  intro a _ b _ hab
  exact Subtype.ext hab

omit [Fintype V] in
theorem degreeSpace_mul {r s : ℕ} {f g : (V → Bool) → ℝ}
    (hf : f ∈ degreeSpace r) (hg : g ∈ degreeSpace s) :
    f * g ∈ degreeSpace (r + s) := by
  refine Submodule.span_induction₂
    (p := fun f g _ _ => f * g ∈ degreeSpace (r + s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro f g ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [← character_symmDiff]
    apply character_mem_degreeSpace
    have hsub : A ∆ B ⊆ A ∪ B := by
      intro v hv
      simp only [Finset.mem_symmDiff] at hv
      rcases hv with hv | hv
      · exact mem_union_left _ hv.1
      · exact mem_union_right _ hv.1
    exact (card_le_card hsub).trans
      ((card_union_le A B).trans (Nat.add_le_add hA hB))
  · intro g _
    simp
  · intro f _
    simp
  · intro f g z _ _ _ hfz hgz
    simpa [add_mul] using (degreeSpace (V := V) (r + s)).add_mem hfz hgz
  · intro f g z _ _ _ hfg hfz
    simpa [mul_add] using (degreeSpace (V := V) (r + s)).add_mem hfg hfz
  · intro c f g _ _ hfg
    simpa [smul_mul_assoc] using (degreeSpace (V := V) (r + s)).smul_mem c hfg
  · intro c f g _ _ hfg
    simpa [mul_smul_comm] using (degreeSpace (V := V) (r + s)).smul_mem c hfg

/-- The character filtration is a `PathSplitSquares.DegreeSystem`. -/
def degreeSystem : PathSplitSquares.DegreeSystem (V → Bool) where
  space := degreeSpace
  mono := degreeSpace_mono
  const_mem := by
    intro c
    rw [show (fun _ : V → Bool => c) = c • character ∅ by
      funext ω
      simp]
    exact (degreeSpace 0).smul_mem c (character_mem_degreeSpace (by simp))
  mul_mem := degreeSpace_mul

omit [Fintype V] [DecidableEq V] in
/-- Each function of bounded degree has a finite character expansion of the same width. -/
theorem exists_expansion {d : ℕ} {f : (V → Bool) → ℝ} (hf : f ∈ degreeSpace d) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Finset V),
      (∀ i, (A i).card ≤ d) ∧ ∑ i, c i • character (A i) = f := by
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hf
  refine ⟨n, c, fun i => (g i).2.choose, ?_, ?_⟩
  · intro i
    exact (g i).2.choose_spec.1
  · rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(g i).2.choose_spec.2]

omit [Fintype V] in
/-- A function of `q` Boolean variables has character degree at most `q`. -/
theorem degree_of_dependsOn {Q : Finset V} {f : (V → Bool) → ℝ}
    (hf : DependsOn Q f) : f ∈ degreeSpace Q.card := by
  let g : (Q → Bool) → ℝ := fun ω => f (extendAssignment Q ω)
  have hg : g ∈ degreeSpace (V := Q) Q.card := by
    rw [show Q.card = Fintype.card Q by simp, degreeSpace_card_eq_top]
    trivial
  obtain ⟨n, c, A, hA, hsum⟩ := exists_expansion hg
  have hfun : f = ∑ i, c i • character ((A i).image Subtype.val) := by
    funext ω
    calc
      f ω = g (restrictAssignment Q ω) := by
        apply hf
        intro v hv
        simp [g, restrictAssignment, extendAssignment, hv]
      _ = (∑ i, c i • character (A i)) (restrictAssignment Q ω) := by
        rw [hsum]
      _ = (∑ i, c i • character ((A i).image Subtype.val)) ω := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [character_restrict]
  rw [hfun]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply character_mem_degreeSpace
  exact (Finset.card_image_le.trans (hA i))

#print axioms character_symmDiff
#print axioms degreeSpace_mul
#print axioms exists_expansion
#print axioms degree_of_dependsOn

end

end XorCharacters
