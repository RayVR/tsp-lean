import TriangleMatching
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# A distribution on perfect matchings

The bound for all signed prices gives a probability of one third at each mark.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem triangle_mixture
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (D : K → Finset I),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      (∀ k p,
        (if p.1 ∈ D k then 1 else 0) +
          (if (R p).1 ∈ D k then 1 else 0) +
          (if (R (R p)).1 ∈ D k then 1 else 0) = (1 : ℕ)) ∧
      ∀ p : I × Bool,
        (∑ k, w k * (if p.1 ∈ D k then 1 else 0)) = 1 / 3 := by
  classical
  let valid := fun D : Finset I ↦ ∀ p : I × Bool,
    (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) +
      (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ)
  let point := fun D : Finset I ↦ fun p : I × Bool ↦
    if p.1 ∈ D then (1 : ℝ) else 0
  let M : Set ((I × Bool) → ℝ) := {x | ∃ D, valid D ∧ x = point D}
  let x₀ : (I × Bool) → ℝ := fun _ ↦ 1 / 3
  have hMfinite : M.Finite := by
    apply (Set.finite_range point).subset
    intro x hx
    obtain ⟨D, _, rfl⟩ := hx
    exact ⟨D, rfl⟩
  have hx₀ : x₀ ∈ convexHull ℝ M := by
    by_contra hnot
    obtain ⟨f, s, hs, hsep⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ M) hMfinite.isCompact_convexHull.isClosed hnot
    let e : (I × Bool) → ((I × Bool) → ℝ) := fun p ↦ Pi.single p (1 : ℝ)
    let c := fun p : I × Bool ↦ f (e p)
    let a := fun p : I × Bool ↦ max (c p) 0
    let b := fun p : I × Bool ↦ max (-c p) 0
    have hc (p) : a p - b p = c p := by
      dsimp [a, b]
      exact max_zero_sub_max_neg_zero_eq_self _
    obtain ⟨D, hD, hcost⟩ := cheap_triangle_matching R hR h4 htri a b
      (fun p ↦ le_max_right _ _) (fun p ↦ le_max_right _ _)
    have hexpand (x : (I × Bool) → ℝ) : f x = ∑ p, x p * c p := by
      have hx : (∑ p, x p • e p) = x := by
        ext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc
          (∑ p, x p * e p q) = x q * e q q := by
            apply Fintype.sum_eq_single q
            intro p hp
            have hqp : q ≠ p := Ne.symm hp
            rw [show e p q = 0 by simp [e, Pi.single_apply, hqp]]
            simp
          _ = x q := by simp [e, Pi.single_apply]
      conv_lhs => rw [← hx]
      simp only [map_sum, map_smul, smul_eq_mul, c]
    have hpoint : f (point D) =
        ∑ p, if p.1 ∈ D then c p else 0 := by
      rw [hexpand]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 ∈ D <;> simp [point, hp]
    have hxvalue : f x₀ = (1 / 3 : ℝ) * ∑ p, c p := by
      rw [hexpand]
      simp only [x₀, ← Finset.mul_sum]
    have hcost' : 3 * (∑ p, if p.1 ∈ D then c p else 0) ≤ ∑ p, c p := by
      simpa only [hc] using hcost
    have hle : f (point D) ≤ f x₀ := by
      rw [hpoint, hxvalue]
      norm_num
      linarith
    have hmem : point D ∈ convexHull ℝ M :=
      subset_convexHull ℝ M ⟨D, hD, rfl⟩
    exact not_le_of_gt (hs.trans (hsep (point D) hmem)) hle
  rw [mem_convexHull_iff_exists_fintype] at hx₀
  obtain ⟨K, hK, w, y, hw, hsum, hy, heq⟩ := hx₀
  let D : K → Finset I := fun k ↦ Classical.choose (hy k)
  have hD (k : K) : valid (D k) := (Classical.choose_spec (hy k)).1
  have hyD (k : K) : y k = point (D k) := (Classical.choose_spec (hy k)).2
  refine ⟨K, hK, w, D, hw, hsum, ?_, ?_⟩
  · intro k p
    exact hD k p
  · intro p
    have hp := congrFun heq p
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, hyD, point, x₀] at hp
    exact hp

#print axioms RailBridge.triangle_mixture

end

end RailBridge
