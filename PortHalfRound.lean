import FractionalCuts
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Half-integral matrix from a port split

A symmetric matrix `b` in `doublyStochastic ℝ (V × Bool)` has port sum `x` on `V`.
The Birkhoff theorem gives `b` as a convex combination of permutations on `V × Bool`.
One permutation with weight more than `0` has a cost not more than the mean cost of `b`.
The average of that permutation and its transpose has port sum `y` on `V`.
This half-integral matrix `y` keeps symmetry, zero diagonal, row sum `2`, and `up` sum `1`.
It also keeps the zero entries of `x` and has an objective value not more than `FractionalCuts.objective c x`.
-/

namespace TightChain

open Finset Matrix
open scoped BigOperators

noncomputable section

private lemma exists_pos_le_weighted_mean {ι : Type*} [Fintype ι]
    {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ i, 0 < w i ∧ f i ≤ ∑ j, w j * f j := by
  by_contra h
  push_neg at h
  set m : ℝ := ∑ j, w j * f j
  have hex : ∃ i : ι, 0 < w i := by
    by_contra hzero
    push_neg at hzero
    have hall : ∀ i : ι, w i = 0 := fun i => le_antisymm (hzero i) (hw0 i)
    rw [sum_eq_zero fun i _ => hall i] at hw1
    norm_num at hw1
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : ∀ i ∈ univ, w i * m ≤ w i * f i := by
    intro i _
    rcases lt_or_eq_of_le (hw0 i) with hpos | heq
    · exact mul_le_mul_of_nonneg_left (h i hpos).le (hw0 i)
    · rw [← heq, zero_mul, zero_mul]
  have hlt : ∑ i : ι, w i * m < ∑ i : ι, w i * f i :=
    sum_lt_sum hle ⟨i₀, mem_univ i₀, mul_lt_mul_of_pos_left (h i₀ hi₀) hi₀⟩
  have hleft : (∑ i : ι, w i * m) = m := by
    rw [← sum_mul, hw1, one_mul]
  rw [hleft] at hlt
  exact lt_irrefl m hlt

private def symmPerm {P : Type*} [DecidableEq P] (σ : Equiv.Perm P) (p q : P) : ℝ :=
  ((if σ p = q then (1 : ℝ) else 0) + (if σ q = p then (1 : ℝ) else 0)) / 2

private def projPort {V : Type*} [DecidableEq V] (σ : Equiv.Perm (V × Bool)) (u v : V) : ℝ :=
  ∑ a : Bool, ∑ d : Bool, symmPerm σ (u, a) (v, d)

private lemma symmPerm_symm {P : Type*} [DecidableEq P] (σ : Equiv.Perm P) (p q : P) :
    symmPerm σ p q = symmPerm σ q p := by
  unfold symmPerm
  ring

private lemma symmPerm_nonneg {P : Type*} [DecidableEq P] (σ : Equiv.Perm P) (p q : P) :
    0 ≤ symmPerm σ p q := by
  unfold symmPerm
  split_ifs <;> norm_num

private lemma symmPerm_row_sum {P : Type*} [Fintype P] [DecidableEq P]
    (σ : Equiv.Perm P) (p : P) :
    ∑ q : P, symmPerm σ p q = 1 := by
  unfold symmPerm
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib]
  have h1 : (∑ q : P, if σ p = q then (1 : ℝ) else 0) = 1 := by
    simp
  have h2 : (∑ q : P, if σ q = p then (1 : ℝ) else 0) = 1 := by
    have hiff (q : P) : (σ q = p) ↔ (q = σ.symm p) := Equiv.apply_eq_iff_eq_symm_apply σ
    simp_rw [hiff]
    simp
  rw [h1, h2]
  norm_num

private lemma objective_of_port_sum {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) {z : V → V → ℝ} {M : (V × Bool) → (V × Bool) → ℝ}
    (hproj : ∀ u v, (∑ a : Bool, ∑ d : Bool, M (u, a) (v, d)) = z u v) :
    FractionalCuts.objective c z =
      (1 / 2 : ℝ) * ∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * M p q := by
  unfold FractionalCuts.objective
  congr 1
  calc
    ∑ u : V, ∑ v : V, c u v * z u v
        = ∑ u : V, ∑ v : V, c u v * (∑ a : Bool, ∑ d : Bool, M (u, a) (v, d)) := by
            simp_rw [hproj]
    _ = ∑ u : V, ∑ v : V, ∑ a : Bool, ∑ d : Bool, c u v * M (u, a) (v, d) := by
            simp_rw [mul_sum]
    _ = ∑ u : V, ∑ a : Bool, ∑ v : V, ∑ d : Bool, c u v * M (u, a) (v, d) := by
            refine sum_congr rfl fun u _ => ?_
            rw [sum_comm]
    _ = ∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * M p q := by
            simp_rw [Fintype.sum_prod_type]

/-- A symmetric port split `b` on `V × Bool` gives a half-integral matrix `y` on `V`.
The matrix `y` keeps symmetry, zero diagonal, row sum `2`, and `up` sum `1`.
It also keeps the zero entries of `x` and has an objective value not more than
`FractionalCuts.objective c x`. -/
theorem half_of_port_split {V : Type} [Fintype V] [DecidableEq V]
    {x c : V → V → ℝ}
    (hxdiag : ∀ u, x u u = 0)
    (hc : ∀ u v, c u v = c v u)
    {up : V → V → Prop} [DecidableRel up]
    {b : (V × Bool) → (V × Bool) → ℝ}
    (hbsym : ∀ p q, b p q = b q p)
    (hbnn : ∀ p q, 0 ≤ b p q)
    (hbrow : ∀ p, ∑ q, b p q = 1)
    (hbproj : ∀ u v, (∑ a : Bool, ∑ d : Bool, b (u, a) (v, d)) = x u v)
    (hbup : ∀ u, (∃ w, up u w) → ∀ v a d, 0 < b (u, a) (v, d) → (a = true ↔ up u v)) :
    ∃ y : V → V → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ u, y u u = 0) ∧
      (∀ u v, 0 ≤ y u v) ∧
      (∀ u, ∑ v, y u v = 2) ∧
      (∀ u, (∃ v, up u v) → (∑ v, if up u v then y u v else 0) = 1) ∧
      (∀ u v, ∃ k : ℕ, 2 * y u v = k) ∧
      (∀ u v, x u v = 0 → y u v = 0) ∧
      FractionalCuts.objective c y ≤ FractionalCuts.objective c x := by
  let M : Matrix (V × Bool) (V × Bool) ℝ := b
  have hM : M ∈ doublyStochastic ℝ (V × Bool) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨hbnn, hbrow, fun q => ?_⟩
    simpa [M, hbsym _ q] using hbrow q
  obtain ⟨μ, hμ0, hμ1, hμM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry (p q : V × Bool) :
      (∑ τ : Equiv.Perm (V × Bool), if τ p = q then μ τ else 0) = b p q := by
    calc
      _ = ∑ τ : Equiv.Perm (V × Bool), (μ τ • τ.permMatrix ℝ) p q := by
        refine sum_congr rfl fun τ _ => ?_
        simp [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, eq_comm]
      _ = (∑ τ : Equiv.Perm (V × Bool), μ τ • τ.permMatrix ℝ) p q := by
        rw [Finset.sum_apply, Finset.sum_apply]
      _ = b p q := congrFun (congrFun hμM p) q
  let permCost : Equiv.Perm (V × Bool) → ℝ := fun τ => ∑ p : V × Bool, c p.1 (τ p).1
  obtain ⟨σ, hσpos, hσle⟩ := exists_pos_le_weighted_mean hμ0 hμ1 (f := permCost)
  have hσsupp : ∀ p : V × Bool, 0 < b p (σ p) := by
    intro p
    rw [← hentry p (σ p)]
    refine lt_of_lt_of_le ?_
      (single_le_sum
        (f := fun τ : Equiv.Perm (V × Bool) => if τ p = σ p then μ τ else 0)
        (fun τ _ => by dsimp only; split_ifs <;> [exact hμ0 τ; exact le_rfl])
        (mem_univ σ))
    simpa using hσpos
  have hsymm_supp : ∀ p q : V × Bool, symmPerm σ p q ≠ 0 → 0 < b p q := by
    intro p q hne
    by_cases h1 : σ p = q
    · rw [← h1]
      exact hσsupp p
    · by_cases h2 : σ q = p
      · rw [hbsym, ← h2]
        exact hσsupp q
      · exfalso
        exact hne (by simp [symmPerm, h1, h2])
  have hzero : ∀ u v : V, x u v = 0 → projPort σ u v = 0 := by
    intro u v hxv
    refine sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
    by_contra hne
    have hpos : 0 < b (u, a) (v, d) := hsymm_supp (u, a) (v, d) hne
    have hle1 : b (u, a) (v, d) ≤ ∑ d' : Bool, b (u, a) (v, d') :=
      single_le_sum (fun d' _ => hbnn (u, a) (v, d')) (mem_univ d)
    have hle2 : (∑ d' : Bool, b (u, a) (v, d')) ≤
        ∑ a' : Bool, ∑ d' : Bool, b (u, a') (v, d') :=
      single_le_sum (fun a' _ => sum_nonneg fun d' _ => hbnn (u, a') (v, d')) (mem_univ a)
    rw [hbproj u v, hxv] at hle2
    linarith
  refine ⟨projPort σ, ?_, ?_, ?_, ?_, ?_, ?_, hzero, ?_⟩
  · intro u v
    unfold projPort
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => symmPerm_symm σ (u, a) (v, d)
  · intro u
    exact hzero u u (hxdiag u)
  · intro u v
    exact sum_nonneg fun a _ => sum_nonneg fun d _ => symmPerm_nonneg σ (u, a) (v, d)
  · intro u
    calc
      ∑ v : V, projPort σ u v
          = ∑ a : Bool, ∑ v : V, ∑ d : Bool, symmPerm σ (u, a) (v, d) := by
              unfold projPort
              rw [sum_comm]
      _ = ∑ a : Bool, ∑ q : V × Bool, symmPerm σ (u, a) q := by
              refine sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type]
      _ = ∑ _a : Bool, (1 : ℝ) := by
              refine sum_congr rfl fun a _ => symmPerm_row_sum σ (u, a)
      _ = 2 := by norm_num
  · intro u hu
    have hterm : ∀ v : V,
        (if up u v then projPort σ u v else 0) = ∑ d : Bool, symmPerm σ (u, true) (v, d) := by
      intro v
      have hfalse : ∀ d : Bool, (if up u v then symmPerm σ (u, false) (v, d) else 0) = 0 := by
        intro d
        by_cases huv : up u v
        · rw [if_pos huv]
          by_contra hne
          have hiff := hbup u hu v false d (hsymm_supp (u, false) (v, d) hne)
          simp [huv] at hiff
        · rw [if_neg huv]
      have htrue : ∀ d : Bool,
          (if up u v then symmPerm σ (u, true) (v, d) else 0) = symmPerm σ (u, true) (v, d) := by
        intro d
        by_cases huv : up u v
        · rw [if_pos huv]
        · rw [if_neg huv]
          symm
          by_contra hne
          have hiff := hbup u hu v true d (hsymm_supp (u, true) (v, d) hne)
          simp [huv] at hiff
      unfold projPort
      rw [Fintype.sum_bool]
      by_cases huv : up u v
      · rw [if_pos huv]
        have hf0 : ∑ d : Bool, symmPerm σ (u, false) (v, d) = 0 :=
          sum_eq_zero fun d _ => by simpa [huv] using hfalse d
        rw [hf0, add_zero]
      · rw [if_neg huv]
        symm
        exact sum_eq_zero fun d _ => by simpa [huv] using (htrue d).symm
    calc
      ∑ v : V, (if up u v then projPort σ u v else 0)
          = ∑ v : V, ∑ d : Bool, symmPerm σ (u, true) (v, d) :=
              sum_congr rfl fun v _ => hterm v
      _ = ∑ q : V × Bool, symmPerm σ (u, true) q := (Fintype.sum_prod_type _).symm
      _ = 1 := symmPerm_row_sum σ (u, true)
  · intro u v
    refine ⟨∑ a : Bool, ∑ d : Bool,
      ((if σ (u, a) = (v, d) then 1 else 0) + (if σ (v, d) = (u, a) then 1 else 0)), ?_⟩
    unfold projPort symmPerm
    rw [mul_sum]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    ring
  · rw [objective_of_port_sum c (z := projPort σ) (M := symmPerm σ) (fun _ _ => rfl),
      objective_of_port_sum c hbproj]
    have hcost_y :
        (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * symmPerm σ p q) = permCost σ := by
      have hsplit :
          (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * symmPerm σ p q) =
            ((∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * (if σ p = q then (1 : ℝ) else 0)) +
              (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * (if σ q = p then (1 : ℝ) else 0))) *
                (2 : ℝ)⁻¹ := by
        simp only [symmPerm, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_add, sum_add_distrib]
      have h1 :
          (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * (if σ p = q then (1 : ℝ) else 0)) =
            permCost σ := by
        refine sum_congr rfl fun p _ => ?_
        simp [permCost]
      have h2 :
          (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * (if σ q = p then (1 : ℝ) else 0)) =
            permCost σ := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        simp [permCost, hc]
      rw [hsplit, h1, h2]
      ring
    have hcost_b :
        (∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * b p q) =
          ∑ τ : Equiv.Perm (V × Bool), μ τ * permCost τ := by
      calc
        ∑ p : V × Bool, ∑ q : V × Bool, c p.1 q.1 * b p q
            = ∑ p : V × Bool, ∑ q : V × Bool,
                ∑ τ : Equiv.Perm (V × Bool), c p.1 q.1 * (if τ p = q then μ τ else 0) := by
              simp_rw [← hentry, mul_sum]
        _ = ∑ p : V × Bool, ∑ τ : Equiv.Perm (V × Bool),
                ∑ q : V × Bool, c p.1 q.1 * (if τ p = q then μ τ else 0) := by
              refine sum_congr rfl fun p _ => sum_comm
        _ = ∑ τ : Equiv.Perm (V × Bool), ∑ p : V × Bool,
                ∑ q : V × Bool, c p.1 q.1 * (if τ p = q then μ τ else 0) := sum_comm
        _ = ∑ τ : Equiv.Perm (V × Bool), μ τ * permCost τ := by
              refine sum_congr rfl fun τ _ => ?_
              dsimp only [permCost]
              rw [mul_sum]
              refine sum_congr rfl fun p _ => ?_
              simp [mul_comm]
    rw [hcost_y, hcost_b]
    exact mul_le_mul_of_nonneg_left hσle (by norm_num)

#print axioms half_of_port_split

end

end TightChain
