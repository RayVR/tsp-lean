import ArmOrder
import UnionRigid
import LegChange
import PortChange

/-!
# Rigidity of the port table at an extreme point

Finite linear blocks divide the vertex set `Σ i : I, W i`.
A symmetric matrix `z` has value `0` in each block and where `x` is `0`.
Each block has an internal symmetric matrix with zero diagonal and support in `x`.
From each non-top vertex, its sum to higher vertices in the block is `1`.
Its row sum and the `z` row sum have total `2`.
These block matrices and `z` give one matrix on `Σ i : I, W i` with tight suffix cuts.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
variable {x z : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- Assemble block matrices and a matrix `z` into one matrix with tight suffix cuts. -/
theorem arm_replacement
    (hz : ∀ u v, z u v = z v u)
    (hz0 : ∀ u v, x u v = 0 → z u v = 0)
    (hzoff : ∀ u v, u.1 = v.1 → z u v = 0)
    (hleg : ∀ i, ∃ y : W i → W i → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ u, y u u = 0) ∧
      (∀ u v, x ⟨i, u⟩ ⟨i, v⟩ = 0 → y u v = 0) ∧
      (∀ u, u ≠ ⊤ → (∑ v, if u < v then y u v else 0) = 1) ∧
      (∀ u, (∑ v, y u v) + (∑ q : Σ k, W k, z ⟨i, u⟩ q) = 2) ∧
      (∀ q : ℕ, (∀ u, ∃ n : ℤ, (q : ℝ) * ∑ v, z ⟨i,u⟩ v = n) →
        ∀ u v, ∃ n : ℤ, (q : ℝ) * y u v = n)) :
    ∃ y : (Σ i, W i) → (Σ i, W i) → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ v, y v v = 0) ∧
      (∀ v, ∑ w, y v w = 2) ∧
      (∀ u v, x u v = 0 → y u v = 0) ∧
      (∀ i (w : W i), cutWeight y
        ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) ∧
      (∀ u v, u.1 ≠ v.1 → y u v = z u v) ∧
      (∀ q : ℕ, (∀ u v, ∃ n : ℤ, (q : ℝ) * z u v = n) →
        ∀ u v, ∃ n : ℤ, (q : ℝ) * y u v = n) := by
  choose f hfsym hfdiag hfzero hfup hfrow hq using hleg
  let y : (Σ i, W i) → (Σ i, W i) → ℝ := fun u v =>
    if h : u.1 = v.1 then f u.1 u.2 (h ▸ v.2) else z u v
  have hysym : ∀ u v, y u v = y v u := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simpa [y] using hfsym i a b
    · have hji : j ≠ i := Ne.symm hij
      simpa [y, hij, hji] using hz ⟨i, a⟩ ⟨j, b⟩
  have hydiag : ∀ v, y v v = 0 := by
    rintro ⟨i, a⟩
    simpa [y] using hfdiag i a
  have hyrow : ∀ v, ∑ w, y v w = 2 := by
    rintro ⟨i, a⟩
    have hsplit : ∀ w : Σ k, W k,
        y ⟨i, a⟩ w = (if h : i = w.1 then f i a (h ▸ w.2) else 0) + z ⟨i, a⟩ w := by
      rintro ⟨j, b⟩
      by_cases hij : i = j
      · subst hij
        simp [y, hzoff ⟨i, a⟩ ⟨i, b⟩ rfl]
      · simp [y, hij]
    rw [Finset.sum_congr rfl fun w _ => hsplit w, Finset.sum_add_distrib]
    have hin :
        (∑ w : Σ k, W k, if h : i = w.1 then f i a (h ▸ w.2) else 0) =
          ∑ b : W i, f i a b := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hin]
    exact hfrow i a
  have hyzero : ∀ u v, x u v = 0 → y u v = 0 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h0
    by_cases hij : i = j
    · subst hij
      simpa [y] using hfzero i a b h0
    · simpa [y, hij] using hz0 ⟨i, a⟩ ⟨j, b⟩ h0
  have hyout : ∀ u : Σ i, W i, (∃ v, armUp u v) → (∑ v, if armUp u v then y u v else 0) = 1 := by
    rintro ⟨i, a⟩ hv
    have ha : a ≠ ⊤ := (exists_armUp_iff_ne_top i a).mp hv
    rw [sum_armUp_eq (fun v => y ⟨i, a⟩ v) i a]
    simpa [y] using hfup i a ha
  have hyt : ∀ i (w : W i), cutWeight y
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2 :=
    tight_suffixes_of_armUp_hout hysym hydiag hyrow hyout
  have hyoff : ∀ u v, u.1 ≠ v.1 → y u v = z u v := by
    intro u v h
    simp [y, h]
  refine ⟨y, hysym, hydiag, hyrow, hyzero, hyt, hyoff, ?_⟩
  intro q h
  have hsum (u : Σ i, W i) : ∃ n : ℤ, (q : ℝ) * ∑ v, z u v = n := by
    choose n hn using h u
    refine ⟨∑ v, n v, ?_⟩
    rw [Finset.mul_sum]
    simp_rw [hn, Int.cast_sum]
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simpa [y] using hq i q (fun u => hsum ⟨i,u⟩) a b
  · rw [hyoff _ _ hij]
    exact h _ _

#print axioms arm_replacement

variable [∀ i, OrderBot (W i)]

/-- The support, port totals and tight unions fix all external weights. -/
theorem external_rigid
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hz : ∀ u v, z u v = z v u)
    (hz0 : ∀ u v, x u v = 0 → z u v = 0)
    (hzoff : ∀ u v, u.1 = v.1 → z u v = 0)
    (hr : ∀ p, (∑ q, portWeight legPort z p q) = ∑ q, portWeight legPort x p q)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 →
      cutWeight (portWeight legPort z) (univ.filter fun p : I × Bool => p.1 ∈ S) = 2) :
    (∀ u v, u.1 ≠ v.1 → z u v = x u v) ∧
    (∀ q : ℕ, (∀ u v, ∃ n : ℤ, (q : ℝ) * z u v = n) →
      ∀ u v, ∃ n : ℤ, (q : ℝ) * x u v = n) := by
  have hf : SubtourFeasible x := hx.1
  have hleg (i : I) :=
    let h := port_totals hf ht hz0 hzoff hr i
    leg_change hf (Sigma.mk i) (fun _ _ e => by cases e; rfl)
      (ht i) (fun u => ∑ v, z ⟨i,u⟩ v) h.1 h.2.1 h.2.2
  obtain ⟨y, hy, hd, hr', hy0, hty, he, hq⟩ := arm_replacement hz hz0 hzoff hleg
  have heq : y = x := by
    refine tight_union_rigid hx ht ?_ hy hd hr' hy0 hty
    intro S hS hSc hc
    rw [← cutWeight_legPort, portWeight_congr_external he]
    exact hs S hS hSc hc
  subst y
  exact ⟨fun u v h => (he u v h).symm, hq⟩

/-- The compressed table is the only signed solution on its support with these degrees and tight cuts. -/
theorem port_rigid
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {b : (I × Bool) → (I × Bool) → ℝ}
    (hb : ∀ p q, b p q = b q p)
    (hb0 : ∀ p q, portWeight legPort x p q = 0 → b p q = 0)
    (hr : ∀ p, (∑ q, b p q) = ∑ q, portWeight legPort x p q)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 →
      cutWeight b (univ.filter fun p : I × Bool => p.1 ∈ S) = 2) :
    b = portWeight legPort x := by
  have hf : SubtourFeasible x := hx.1
  obtain ⟨z, hz, h0, hoff, hproj⟩ := port_change legPort hf.symm hb hb0
  subst b
  exact portWeight_congr_external (external_rigid hx ht hz h0 hoff hr hs).1

#print axioms external_rigid
#print axioms port_rigid

end TightChain
