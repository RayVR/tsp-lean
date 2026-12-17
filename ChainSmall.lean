import ChainMinority
import ChainDegree
import ChainSplit
import ChainCut

/-!
The side inequality applies to a small color class and a different moment function.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The side inequality holds for a small color class. -/
theorem small_side_bound {τ : V → V} {p d : ℕ}
    (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2 * p + 3) (hp : 11 * (96 * d + 21) + 12 ≤ p)
    (H : Finset (V × V) → ℝ) (f : V → Bool) (b : Bool)
    (hnc : ∃ u v, f u ≠ f v)
    (hA : (univ.filter (fun u => f u = b)).card ≤ 96 * d + 21)
    (hH_sum : ∀ S, S.card ≤ (univ.filter (fun u => f u = b)).card →
      ∀ u, ∑ v : V, H (insert (u, v) S) = H S)
    (hH_symm : ∀ S, S.card ≤ (univ.filter (fun u => f u = b)).card →
      ∀ u v, H (insert (u, v) S) = H (insert (v, u) S))
    (hH_nonneg : ∀ S, S.card ≤ (univ.filter (fun u => f u = b)).card + 1 → 0 ≤ H S)
    (habs : ∀ S, S.card ≤ (univ.filter (fun u => f u = b)).card →
      sideMoment τ p S = 0 → H S = 0)
    (r : ℝ)
    (hr : r ≤ 2 ∨ (r ≤ 4 ∧ ∃ c, ∀ u ∈ tips τ univ, f u = c)) :
    r * H ∅ ≤
      ((univ.filter (fun u => f u ≠ f (τ u))).card : ℝ) * H ∅ +
        ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), H {(u, v)} := by
  let A : Finset V := univ.filter (fun u => f u = b)
  let m : Finset (V × V) → ℝ := sideMoment τ p
  let mismatch : ℝ := ((univ.filter (fun u => f u ≠ f (τ u))).card : ℝ)
  let c : ℝ := (r - mismatch) / 2
  let w : V → V → ℝ := fun _ v => if v ∈ Aᶜ then 1 else 0
  have hAc : A.card ≤ 96 * d + 21 := by simpa only [A] using hA
  have weight_sum (u : V) (g : V → ℝ) :
      ∑ v : V, w u v * g v = ∑ v ∈ Aᶜ, g v := by
    calc
      ∑ v : V, w u v * g v = ∑ v ∈ univ, if v ∈ Aᶜ then g v else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases hv : v ∈ A
        · have hvc : v ∉ Aᶜ := by simpa using hv
          simp [w, hv, hvc]
        · have hvc : v ∈ Aᶜ := by simpa using hv
          simp [w, hv, hvc]
      _ = ∑ v ∈ univ.filter (fun v => v ∈ Aᶜ), g v :=
        (sum_filter (fun v => v ∈ Aᶜ) g).symm
      _ = ∑ v ∈ Aᶜ, g v := by
        congr 1
        ext v
        simp
  have hm_sum : ∀ S, S.card ≤ A.card → ∀ u,
      ∑ v : V, m (insert (u, v) S) = m S := by
    intro S hS u
    exact sideMoment_degree hτ ht hV (by omega) u
  have hm_symm : ∀ S, S.card ≤ A.card → ∀ u v,
      m (insert (u, v) S) = m (insert (v, u) S) := by
    intro S _ u v
    exact sideMoment_swap τ p S u v
  have hm_nonneg : ∀ S, S.card ≤ A.card + 1 → 0 ≤ m S := by
    intro S hS
    exact sideMoment_nonneg hτ ht hV (by omega)
  have hineq : ∀ S, S.card ≤ A.card → 0 < m S →
      c * m S ≤ ∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S) := by
    intro S hS hmpos
    let X : V → V → ℝ := fun u v => m (insert (u, v) S) / m S
    have hside := conditional_side hτ ht hV (by omega) S hS hmpos f hnc
    have hrY : r ≤ mismatch +
        ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v := by
      rcases hr with hr2 | ⟨hr4, hmono⟩
      · exact hr2.trans (by simpa only [mismatch, X, m] using hside.1)
      · exact hr4.trans (by simpa only [mismatch, X, m] using hside.2 hmono)
    have hdir_mul :
        (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) * m S =
          ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), m (insert (u, v) S) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      exact div_mul_cancel₀ _ hmpos.ne'
    have hmul := mul_le_mul_of_nonneg_right hrY hmpos.le
    have hdirect := directed_cut_eq_two_mul (fun u v => hm_symm S hS u v) f b
    have hcross :
        ∑ u ∈ A, ∑ v ∈ Aᶜ, m (insert (u, v) S) =
          ∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S) := by
      apply Finset.sum_congr rfl
      intro u _
      exact (weight_sum u (fun v => m (insert (u, v) S))).symm
    rw [add_mul, hdir_mul] at hmul
    rw [hdirect] at hmul
    rw [hcross] at hmul
    change (r - mismatch) / 2 * m S ≤ _
    linarith
  have htransfer := transfer_row_constraint A m H hm_sum
    (by simpa only [A] using hH_sum) hm_symm (by simpa only [A] using hH_symm)
    hm_nonneg (by simpa only [A] using hH_nonneg) (by simpa only [A, m] using habs)
    w c hineq
  have hcrossH :
      ∑ u ∈ A, ∑ v : V, w u v * H {(u, v)} =
        ∑ u ∈ A, ∑ v ∈ Aᶜ, H {(u, v)} := by
    apply Finset.sum_congr rfl
    intro u _
    exact weight_sum u (fun v => H {(u, v)})
  rw [hcrossH] at htransfer
  have hH_single (u v : V) : H {(u, v)} = H {(v, u)} := by
    simpa using hH_symm ∅ (by simp) u v
  have hdirectH := directed_cut_eq_two_mul hH_single f b
  change _ = 2 * ∑ u ∈ A, ∑ v ∈ Aᶜ, H {(u, v)} at hdirectH
  change c * H ∅ ≤ _ at htransfer
  change r * H ∅ ≤ mismatch * H ∅ + _
  rw [hdirectH]
  change (r - mismatch) / 2 * H ∅ ≤ _ at htransfer
  linarith

#print axioms small_side_bound

end TerminalChains
