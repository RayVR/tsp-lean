import TrianglePatterns
import TriangleRailCost
import TriangleFullConnector

/-!
# Projection of an even walk to a triangle pattern

The parity, support and cost of one walk determine one finite triangle pattern.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

/-- A supported connected even walk projects to a triangle pattern. -/
theorem triangle_projection
    (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ g, PathSubtour.Nonconstant g →
      2 ≤ railCut f g ∧ Even (railCut f g)) :
    ∃ D A F,
      TrianglePattern R D A F ∧
      Fintype.card I * (n + 2) + D.card * n + 2 * F.card ≤
        ∑ i, railPrice R f i := by
  have hl : ∀ i, LocalRailBound R f i :=
    localRailBound_of_walk hn hsize hR hsep hv hx f hf hsupp hcut
  let D : Finset I := evenRails R f
  let A : Finset (I × Bool) := activePorts R f
  let F : Finset I := univ.filter fun i =>
    i ∈ D ∧ 0 < railCapCount R f (i, false) ∧
    0 < railCapCount R f (i, true) ∧
    ∀ t, 0 < railStepCount f i t
  refine ⟨D, A, F, ?_, ?_⟩
  · constructor
    · intro p
      have he := triangle_cap_even hR htri f p
      rw [Nat.even_add, Nat.even_add] at he
      unfold D Hits
      simp_rw [evenRails_iff hl]
      split_ifs <;> simp_all
    · intro p
      exact activePorts_rotate htri p
    · intro i
      exact activePorts_rail hl i
    · intro i hi
      have hne : ¬Even (railCapCount R f (i, false)) := by
        intro he
        exact hi (by
          unfold D
          exact (evenRails_iff hl (i, false)).2 he)
      exact activePorts_odd hl i (Nat.not_even_iff_odd.mp hne)
    · intro i hi
      have hfull := (mem_filter.mp hi).2
      exact ⟨hfull.1, (activePorts_mem _).2 (Or.inl hfull.2.1),
        (activePorts_mem _).2 (Or.inl hfull.2.2.1)⟩
    · intro g hcap hrail
      apply activePorts_constant hn hsize hR hsep hv hx f hf hsupp hcut g hcap
      · intro i ho
        apply hrail i
        exact Or.inl fun hi => (Nat.not_even_iff_odd.mpr ho)
          ((evenRails_iff hl (i, false)).1 hi)
      · intro i he ha hb hs
        apply hrail i
        apply Or.inr
        exact mem_filter.mpr ⟨mem_univ _,
          (show i ∈ D from (evenRails_iff hl (i, false)).2 he), ha, hb, hs⟩
  · let b (i : I) := n + 2 + (if i ∈ D then n else 0) +
      (if i ∈ F then 2 else 0)
    have hb (i : I) : b i ≤ railPrice R f i := by
      by_cases hi : i ∈ F
      · have hfull := (mem_filter.mp hi).2
        have he : Even (railCapCount R f (i, false)) :=
          (evenRails_iff hl (i, false)).1 hfull.1
        simp only [b, if_pos hi]
        exact (railPrice_lower hl i).2 he hfull.2.1 hfull.2.2.1 hfull.2.2.2
      · simp only [b, if_neg hi, add_zero]
        exact (railPrice_lower hl i).1
    have hsum : (∑ i, b i) =
        Fintype.card I * (n + 2) + D.card * n + 2 * F.card := by
      simp only [b, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
        univ_inter, sum_const, smul_eq_mul, card_univ]
      rw [Nat.mul_add]
      ac_rfl
    rw [← hsum]
    exact sum_le_sum fun i _ => hb i

#print axioms triangle_projection

end

end RailBridge.Subdivision
