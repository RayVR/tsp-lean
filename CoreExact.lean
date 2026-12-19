import CoreWalkBudget

/-!
# Partitions of edge copies

All remaining edge copies together have even degrees.
Addition to one member preserves its connected support.
-/

namespace RailBridge.Subdivision

open Finset

/-- The ordinary cover has a solution with equality on each edge. -/
theorem core_cover_iff_partition {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) {k : ℕ} (hk : 0 < k) :
    CoreCover R k ↔
    ∃ f : Fin (3 * k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ LineCore.incident R i, f j p)) ∧
      (∀ j, Connected (fun p : I × Bool ↦ (p.1,(R p).1))
        (univ.filter fun p ↦ 0 < f j p)) ∧
      ∀ p, (∑ j, f j p) = 2 * k := by
  constructor
  · rintro ⟨f,he,hc,hb⟩
    let d := fun p => 2 * k - ∑ j, f j p
    have hd (p) : (∑ j, f j p) + d p = 2 * k := Nat.add_sub_of_le (hb p)
    have heven (i) : Even (∑ p ∈ LineCore.incident R i, d p) := by
      have ha : Even (∑ p ∈ LineCore.incident R i, ∑ j, f j p) := by
        rw [sum_comm]
        exact even_sum _ fun j _ => he j i
      have hall : Even ((∑ p ∈ LineCore.incident R i, ∑ j, f j p) +
          ∑ p ∈ LineCore.incident R i, d p) := by
        rw [← sum_add_distrib]
        simp_rw [hd]
        exact even_sum _ fun _ _ => even_two_mul k
      exact (Nat.even_add.mp hall).mp ha
    let j₀ : Fin (3*k) := ⟨0,by omega⟩
    let b := fun j p => f j p + if j = j₀ then d p else 0
    refine ⟨b,?_,?_,?_⟩
    · intro j i
      by_cases hj : j = j₀
      · simpa only [b, if_pos hj,sum_add_distrib] using (he j i).add (heven i)
      simpa [b,hj] using he j i
    · intro j g hg u v
      apply hc j g _ u v
      intro p hp
      apply hg
      have h := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ p,h.trans_le (Nat.le_add_right _ _)⟩
    intro p
    simpa [b,sum_add_distrib] using hd p
  rintro ⟨f,he,hc,hb⟩
  exact ⟨f,he,hc,fun p => (hb p).le⟩

#print axioms core_cover_iff_partition

end RailBridge.Subdivision
