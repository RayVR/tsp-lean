import TourHull
import SignedConvex

/-!
A finite homogeneous system presents all signed subtour tests at a fixed level.
-/

namespace SignedPenalty

open Finset LiteralLifting LiftedSubtour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One type lists the scalar slacks of a feasible subtour point. -/
inductive SlackKind (V : Type*) where
  | nonnegQ
  | nonnegX (i j : V)
  | leQ (i j : V)
  | symm (i j : V) (reverse : Bool)
  | diag (i : V) (reverse : Bool)
  | row (i : V) (reverse : Bool)
  | subtour (f : V → Bool)

/-- This finite set contains each scalar slack type. -/
noncomputable def slackKinds : Finset (SlackKind V) := by
  classical
  exact
    {.nonnegQ} ∪
    (univ : Finset (V × V)).image (fun z => .nonnegX z.1 z.2) ∪
    (univ : Finset (V × V)).image (fun z => .leQ z.1 z.2) ∪
    (univ : Finset ((V × V) × Bool)).image (fun z => .symm z.1.1 z.1.2 z.2) ∪
    (univ : Finset (V × Bool)).image (fun z => .diag z.1 z.2) ∪
    (univ : Finset (V × Bool)).image (fun z => .row z.1 z.2) ∪
    (univ : Finset (V → Bool)).image .subtour

private theorem mem_slackKinds (k : SlackKind V) : k ∈ slackKinds (V := V) := by
  classical
  cases k <;> simp [slackKinds]

/-- Evaluate one scalar slack. -/
noncomputable def slackValue (k : SlackKind V) (q : ℝ) (x : V → V → ℝ) : ℝ :=
  match k with
  | .nonnegQ => q
  | .nonnegX i j => x i j
  | .leQ i j => q - x i j
  | .symm i j false => x i j - x j i
  | .symm i j true => x j i - x i j
  | .diag i false => x i i
  | .diag i true => -x i i
  | .row i false => (∑ j : V, x i j) - 2 * q
  | .row i true => 2 * q - ∑ j : V, x i j
  | .subtour f =>
      if ∃ a b : V, f a ≠ f b then
        (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j - 2 * q
      else 0

omit [DecidableEq V] in
private theorem all_slacks_iff_feasible (q : ℝ) (x : V → V → ℝ) :
    (∀ k : SlackKind V, 0 ≤ slackValue k q x) ↔ feasible q x := by
  constructor
  · intro h
    refine ⟨h .nonnegQ,fun i j => h (.nonnegX i j),?_,?_,?_,?_,?_⟩
    · intro i j
      exact sub_nonneg.mp (h (.leQ i j))
    · intro i j
      have h₁ := h (.symm i j false)
      have h₂ := h (.symm i j true)
      simp only [slackValue] at h₁ h₂
      linarith
    · intro i
      have h₁ := h (.diag i false)
      have h₂ := h (.diag i true)
      simp only [slackValue] at h₁ h₂
      linarith
    · intro i
      have h₁ := h (.row i false)
      have h₂ := h (.row i true)
      simp only [slackValue] at h₁ h₂
      linarith
    · intro f hf
      have hs := h (.subtour f)
      simp only [slackValue,if_pos hf,sub_nonneg] at hs
      exact hs
  · intro h k
    cases k with
    | nonnegQ => exact h.nonneg_q
    | nonnegX i j => exact h.nonneg_x i j
    | leQ i j => exact sub_nonneg.mpr (h.le_q i j)
    | symm i j reverse =>
        cases reverse
        · change 0 ≤ x i j - x j i
          rw [h.symm i j]
          exact sub_nonneg.mpr le_rfl
        · change 0 ≤ x j i - x i j
          rw [h.symm j i]
          exact sub_nonneg.mpr le_rfl
    | diag i reverse =>
        cases reverse
        · change 0 ≤ x i i
          rw [h.diag i]
        · change 0 ≤ -x i i
          rw [h.diag i]
          norm_num
    | row i reverse =>
        cases reverse
        · change 0 ≤ (∑ j : V, x i j) - 2 * q
          rw [h.row_sum i]
          exact sub_nonneg.mpr le_rfl
        · change 0 ≤ 2 * q - ∑ j : V, x i j
          rw [h.row_sum i]
          exact sub_nonneg.mpr le_rfl
    | subtour f =>
        by_cases hf : ∃ a b : V, f a ≠ f b
        · simpa only [slackValue,if_pos hf,sub_nonneg] using h.subtour f hf
        · simp [slackValue,hf]

/-- Signed evaluation is a linear map on the moment table. -/
def evalLinear (S : Finset (V × V)) (N : List (V × V)) :
    (Finset (V × V) → ℝ) →ₗ[ℝ] ℝ where
  toFun m := eval m S N
  map_add' m n := by
    simpa only [Pi.add_apply] using eval_add m n S N
  map_smul' c m := by
    change eval (fun T => c * m T) S N = c * eval m S N
    exact eval_const_mul c m S N

/-- Compose one feasible slack with one signed evaluation. -/
noncomputable def slackLinear (k : SlackKind V) (S : Finset (V × V)) (N : List (V × V)) :
    (Finset (V × V) → ℝ) →ₗ[ℝ] ℝ :=
  let q := evalLinear S N
  let x := fun i j : V => evalLinear (insert (i,j) S) N
  match k with
  | .nonnegQ => q
  | .nonnegX i j => x i j
  | .leQ i j => q - x i j
  | .symm i j false => x i j - x j i
  | .symm i j true => x j i - x i j
  | .diag i false => x i i
  | .diag i true => -x i i
  | .row i false => (∑ j : V, x i j) - 2 • q
  | .row i true => 2 • q - ∑ j : V, x i j
  | .subtour f =>
      if ∃ a b : V, f a ≠ f b then
        (1 / 2 : ℝ) • (∑ i : V, ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j) - 2 • q
      else 0

private theorem slackLinear_apply (k : SlackKind V) (S : Finset (V × V))
    (N : List (V × V)) (m : Finset (V × V) → ℝ) :
    slackLinear k S N m =
      slackValue k (eval m S N) (fun i j => eval m (insert (i,j) S) N) := by
  cases k with
  | nonnegQ => rfl
  | nonnegX i j => rfl
  | leQ i j => rfl
  | symm i j reverse => cases reverse <;> rfl
  | diag i reverse => cases reverse <;> rfl
  | row i reverse =>
      cases reverse <;> simp [slackLinear,slackValue,evalLinear,smul_eq_mul]
  | subtour f =>
      by_cases hf : ∃ a b : V, f a ≠ f b
      · simp [slackLinear,slackValue,evalLinear,smul_eq_mul,hf]
      · simp [slackLinear,slackValue,evalLinear,smul_eq_mul,hf]

/-- A bounded list records its length in a finite index. -/
abbrev BoundedList (E : Type*) [Fintype E] (d : ℕ) :=
  Σ n : Fin (d + 1), List.Vector E n

/-- These indices contain all literal tests of total level at most `d`. -/
def testIndices (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ) :
    Finset (Finset E × BoundedList E d) :=
  univ.filter fun z => z.1.card + z.2.2.toList.length ≤ d

/-- A finite homogeneous linear system presents all signed feasibility tests. -/
theorem tests_slacks (d : ℕ) :
    ∃ F : Finset ((Finset (V × V) → ℝ) →ₗ[ℝ] ℝ),
      ∀ m : Finset (V × V) → ℝ,
        (∀ f ∈ F, 0 ≤ f m) ↔
          (∀ (S : Finset (V × V)) (N : List (V × V)),
            S.card + N.length ≤ d →
              feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N)) := by
  classical
  let I := (testIndices (V × V) d).product (slackKinds (V := V))
  let F := I.image fun z => slackLinear z.2 z.1.1 z.1.2.2.toList
  refine ⟨F,fun m => ?_⟩
  constructor
  · intro h S N hbudget
    apply (all_slacks_iff_feasible (eval m S N)
      (fun i j => eval m (insert (i,j) S) N)).mp
    intro k
    have hlen : N.length < d + 1 := by omega
    let n : Fin (d + 1) := ⟨N.length,hlen⟩
    let v : List.Vector (V × V) n := ⟨N,rfl⟩
    let b : BoundedList (V × V) d := ⟨n,v⟩
    have hindex : (S,b) ∈ testIndices (V × V) d := by
      simp [testIndices,b,v,n,hbudget]
    have hmember : slackLinear k S N ∈ F := by
      apply Finset.mem_image.mpr
      refine ⟨((S,b),k),?_,?_⟩
      · exact Finset.mem_product.mpr ⟨hindex,mem_slackKinds k⟩
      · simp [b,v]
    rw [← slackLinear_apply k S N m]
    exact h _ hmember
  · intro h f hf
    obtain ⟨⟨i,k⟩,hik,rfl⟩ := Finset.mem_image.mp hf
    have hi : i ∈ testIndices (V × V) d := (Finset.mem_product.mp hik).1
    have hbudget : i.1.card + i.2.2.toList.length ≤ d :=
      (Finset.mem_filter.mp hi).2
    rw [slackLinear_apply]
    exact (all_slacks_iff_feasible _ _).mpr
      (h i.1 i.2.2.toList hbudget) k

/-- Positive normalization converts the homogeneous tests to `Signed`. -/
theorem scale_tests {d : ℕ} {m : Finset (V × V) → ℝ}
    (htests : ∀ (S : Finset (V × V)) (N : List (V × V)),
      S.card + N.length ≤ d →
        feasible (eval m S N) (fun i j => eval m (insert (i,j) S) N))
    (hm0 : 0 < m ∅) : Signed d ((m ∅)⁻¹ • m) := by
  refine ⟨?_,?_⟩
  · change (m ∅)⁻¹ * m ∅ = 1
    exact inv_mul_cancel₀ hm0.ne'
  · intro S N hbudget
    have hbase := htests S N hbudget
    have hscale : 0 ≤ (m ∅)⁻¹ := (inv_pos.mpr hm0).le
    have hscaled := hbase.combine feasible_zero hscale le_rfl
    change feasible (eval (fun T => (m ∅)⁻¹ * m T) S N)
      (fun u v => eval (fun T => (m ∅)⁻¹ * m T) (insert (u,v) S) N)
    simpa only [eval_const_mul,zero_mul,add_zero] using hscaled

#print axioms tests_slacks
#print axioms scale_tests

end SignedPenalty
