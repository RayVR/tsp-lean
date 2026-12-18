import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compensated finite sums
-/

namespace HalfCuts

open Finset

/-- Distinct strict deficits compensate all unit excesses in a finite sum. -/
theorem compensated_sum (F : Finset ℕ) (p q : ℕ → ℕ)
    (hone : ∀ t ∈ F, p t ≤ q t + 1)
    (hcomp : ∃ u : ℕ → ℕ,
      (∀ t ∈ F, q t < p t → u t ∈ F ∧ p (u t) < q (u t)) ∧
      Set.InjOn u ↑(F.filter fun t => q t < p t)) :
    ∑ t ∈ F, p t ≤ ∑ t ∈ F, q t := by
  obtain ⟨u, hu, hinj⟩ := hcomp
  let D := F.filter fun t => q t < p t
  let G := D.image u
  let K := D ∪ G
  have hDF : D ⊆ F := filter_subset _ _
  have huD (t : ℕ) (ht : t ∈ D) : u t ∈ F ∧ p (u t) < q (u t) := by
    have ht' := mem_filter.mp ht
    exact hu t ht'.1 ht'.2
  have hGF : G ⊆ F := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact (huD t ht).1
  have hDG : Disjoint D G := by
    rw [disjoint_left]
    intro t htD htG
    have hbad := (mem_filter.mp htD).2
    obtain ⟨s, hsD, hst⟩ := mem_image.mp htG
    subst t
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (huD s hsD).2)) hbad
  have hcard : G.card = D.card := by
    change #(D.image u) = #D
    rw [card_image_iff]
    simpa [D] using hinj
  have hpD : (∑ t ∈ D, p t) ≤ (∑ t ∈ D, q t) + D.card := by
    calc
      (∑ t ∈ D, p t) ≤ ∑ t ∈ D, (q t + 1) := by
        exact sum_le_sum fun t ht => hone t (hDF ht)
      _ = (∑ t ∈ D, q t) + D.card := by simp [sum_add_distrib]
  have hpG : (∑ t ∈ G, p t) + G.card ≤ ∑ t ∈ G, q t := by
    calc
      (∑ t ∈ G, p t) + G.card = ∑ t ∈ G, (p t + 1) := by
        simp [sum_add_distrib]
      _ ≤ ∑ t ∈ G, q t := by
        apply sum_le_sum
        intro t ht
        obtain ⟨s, hsD, hst⟩ := mem_image.mp ht
        subst t
        have hg := (huD s hsD).2
        omega
  have hpK : (∑ t ∈ K, p t) ≤ ∑ t ∈ K, q t := by
    have hp := hpD
    have hg := hpG
    rw [hcard] at hg
    dsimp [K]
    rw [sum_union hDG, sum_union hDG]
    omega
  have hKF : K ⊆ F := union_subset hDF hGF
  have hpR : (∑ t ∈ F \ K, p t) ≤ ∑ t ∈ F \ K, q t := by
    apply sum_le_sum
    intro t ht
    have htF := (mem_sdiff.mp ht).1
    have htD : t ∉ D := fun h => (mem_sdiff.mp ht).2 (mem_union_left G h)
    have hnlt : ¬ q t < p t := by
      intro h
      exact htD (mem_filter.mpr ⟨htF, h⟩)
    omega
  have hpSplit : (∑ t ∈ F \ K, p t) + (∑ t ∈ K, p t) = ∑ t ∈ F, p t :=
    sum_sdiff hKF
  have hqSplit : (∑ t ∈ F \ K, q t) + (∑ t ∈ K, q t) = ∑ t ∈ F, q t :=
    sum_sdiff hKF
  omega

#print axioms compensated_sum

end HalfCuts
