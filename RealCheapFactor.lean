import FactorOptimum
import PathSubtour

/-!
# A cheap two-factor in the support of a real point

Each point in the two-factor hull is a mixture of two-factors in its support.
A linear objective selects one cheap two-factor from this mixture.
If a cut uses no edge of the factor, each vertex has two neighbors on its side.
-/

namespace RealCheapFactor

open Finset FractionalCuts FactorGadget HalfCuts PathSubtour

noncomputable section

section SupportHull

variable {V : Type} [Fintype V]

/-- A two-factor entry is not equal to zero if and only if it is equal to one. -/
theorem twoFactor_ne_zero_iff_eq_one {y : V → V → ℝ} (hy : TwoFactor y) (a b : V) :
    y a b ≠ 0 ↔ y a b = 1 := by
  rcases hy.entries a b with h | h <;> simp [h]

private theorem twoFactor_nonneg {y : V → V → ℝ} (hy : TwoFactor y) (a b : V) :
    0 ≤ y a b := by
  rcases hy.entries a b with h | h <;> simp [h]

/-- Each point in the two-factor hull is in the hull of two-factors in its support. -/
theorem twoFactors_support_convexHull {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ {y | TwoFactor y}) :
    x ∈ convexHull ℝ {y | TwoFactor y ∧ ∀ a b, x a b = 0 → y a b = 0} := by
  classical
  obtain ⟨I, hI, p, Y, hp, hsum, hY, havg⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hpos : ∃ i : I, 0 < p i := by
    by_contra h
    push_neg at h
    have hz (i : I) : p i = 0 := le_antisymm (h i) (hp i)
    simp [hz] at hsum
  obtain ⟨i0, hi0⟩ := hpos
  have hsupp (i : I) (hi : 0 < p i) (a b : V) (hx0 : x a b = 0) : Y i a b = 0 := by
    have hval : (∑ j : I, p j * Y j a b) = x a b := by
      have h := congrFun (congrFun havg a) b
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hle : p i * Y i a b ≤ ∑ j : I, p j * Y j a b :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (twoFactor_nonneg (hY j) a b))
        (Finset.mem_univ i)
    rw [hval, hx0] at hle
    nlinarith [twoFactor_nonneg (hY i) a b]
  let Z : I → V → V → ℝ := fun i => if 0 < p i then Y i else Y i0
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨I, hI, p, Z, hp, hsum, ?_, ?_⟩
  · intro i
    dsimp [Z]
    split
    · exact ⟨hY i, hsupp i ‹0 < p i›⟩
    · exact ⟨hY i0, hsupp i0 hi0⟩
  · funext a b
    have hterm (i : I) : p i * Z i a b = p i * Y i a b := by
      by_cases hi : 0 < p i
      · simp [Z, hi]
      · have hpi : p i = 0 := le_antisymm (not_lt.mp hi) (hp i)
        simp [hpi]
    have h := congrFun (congrFun havg a) b
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hterm] using h

/-- Each point in the two-factor hull has a cheap two-factor in its support. -/
theorem cheap_twoFactor_of_convexHull {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ {y | TwoFactor y}) (c : V → V → ℝ) :
    ∃ y, TwoFactor y ∧ objective c y ≤ objective c x ∧ ∀ a b, x a b = 0 → y a b = 0 := by
  obtain ⟨y, ⟨hy, hsupp⟩, hcost⟩ := minimum_of_mixture (twoFactors_support_convexHull hx) c
  exact ⟨y, hy, hcost, hsupp⟩

end SupportHull

section SideCycles

variable {V : Type}

/-- Each vertex of `S` has two or more different neighbors in `S` in the support of `x`. -/
def HasTwoNeighborsIn (x : V → V → ℝ) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ u ∧ w ≠ u ∧ v ≠ w ∧ x u v ≠ 0 ∧ x u w ≠ 0

variable [Fintype V]

/-- If no edge of `y` crosses the cut, each vertex has two neighbors on its side in the support of `x`. -/
theorem side_hasTwoNeighborsIn {x y : V → V → ℝ}
    (hy : TwoFactor y) (hsupp : ∀ a b, x a b = 0 → y a b = 0)
    {z : V → Bool} (hconst : ∀ a b, y a b = 1 → z a = z b) (b : Bool) :
    HasTwoNeighborsIn x (univ.filter fun v => z v = b) := by
  classical
  intro u hu
  have hzu : z u = b := (mem_filter.mp hu).2
  let N : Finset V := univ.filter fun v => y u v = 1
  have hcard : N.card = 2 := by
    have hsum : (∑ v, y u v) = (N.card : ℝ) := by
      calc
        ∑ v, y u v = ∑ v, if y u v = 1 then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro v _
          rcases hy.entries u v with h | h <;> simp [h]
        _ = (N.card : ℝ) := by
          rw [card_filter, Nat.cast_sum]
          simp
    rw [hy.row] at hsum
    exact_mod_cast hsum.symm
  obtain ⟨v, w, hvw, hN⟩ := card_eq_two.mp hcard
  have hyv : y u v = 1 := (mem_filter.mp (hN ▸ by simp : v ∈ N)).2
  have hyw : y u w = 1 := (mem_filter.mp (hN ▸ by simp : w ∈ N)).2
  have hvu : v ≠ u := by
    intro h
    subst h
    rw [hy.diag] at hyv
    norm_num at hyv
  have hwu : w ≠ u := by
    intro h
    subst h
    rw [hy.diag] at hyw
    norm_num at hyw
  have hvS : v ∈ univ.filter fun t => z t = b := by
    simp [(hconst u v hyv).symm.trans hzu]
  have hwS : w ∈ univ.filter fun t => z t = b := by
    simp [(hconst u w hyw).symm.trans hzu]
  have hxv : x u v ≠ 0 := fun hx0 => by
    have := hsupp u v hx0
    linarith
  have hxw : x u w ≠ 0 := fun hx0 => by
    have := hsupp u w hx0
    linarith
  exact ⟨v, hvS, w, hwS, hvu, hwu, hvw, hxv, hxw⟩

end SideCycles

section FactorCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The complement of the `true` side of a Boolean map is the `false` side. -/
theorem compl_filter_eq_true (z : V → Bool) :
    (univ.filter fun v => z v = true)ᶜ = univ.filter fun v => z v = false := by
  ext v
  cases z v <;> simp

/-- A `Nonconstant` map that respects `y` gives two nonempty sets.
Each side obeys `HasTwoNeighborsIn x`. -/
theorem sides_hasTwoNeighborsIn {x y : V → V → ℝ}
    (hy : TwoFactor y) (hsupp : ∀ a b, x a b = 0 → y a b = 0)
    {z : V → Bool} (hnc : PathSubtour.Nonconstant z)
    (hconst : ∀ a b, y a b = 1 → z a = z b) :
    let S := univ.filter fun v => z v = true
    S.Nonempty ∧ Sᶜ.Nonempty ∧ HasTwoNeighborsIn x S ∧ HasTwoNeighborsIn x Sᶜ := by
  dsimp only
  obtain ⟨u, v, huv⟩ := hnc
  have hSne : (univ.filter fun t => z t = true).Nonempty := by
    cases hu : z u <;> cases hv : z v
    · exact False.elim (huv (hu.trans hv.symm))
    · exact ⟨v, by simp [hv]⟩
    · exact ⟨u, by simp [hu]⟩
    · exact False.elim (huv (hu.trans hv.symm))
  have hScne : (univ.filter fun t => z t = true)ᶜ.Nonempty := by
    rw [compl_filter_eq_true]
    cases hu : z u <;> cases hv : z v
    · exact False.elim (huv (hu.trans hv.symm))
    · exact ⟨u, by simp [hu]⟩
    · exact ⟨v, by simp [hv]⟩
    · exact False.elim (huv (hu.trans hv.symm))
  refine ⟨hSne, hScne, side_hasTwoNeighborsIn hy hsupp hconst true, ?_⟩
  rw [compl_filter_eq_true]
  exact side_hasTwoNeighborsIn hy hsupp hconst false

end FactorCut

#print axioms twoFactors_support_convexHull
#print axioms cheap_twoFactor_of_convexHull
#print axioms side_hasTwoNeighborsIn
#print axioms sides_hasTwoNeighborsIn

end
end RealCheapFactor
