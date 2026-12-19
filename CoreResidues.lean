import CoreCosts

/-!
# Minimum loads for arbitrary numbers of walks

The bad counts are 3 modulo 6. Complete the list to one of those counts
to prove the lower bound. In one case it suffices to remove a member.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] (R : Equiv.Perm (I × Bool))

theorem edgeLoads_fewer {n m b : ℕ} (h : b ∈ edgeLoads R n) (hle : m ≤ n) :
    b ∈ edgeLoads R m := by
  obtain ⟨f,he,hc,hb⟩ := h
  let σ := Fin.castLEEmb hle
  refine ⟨fun j => f (σ j), fun j => he _, fun j => hc _, ?_⟩
  intro p
  apply le_trans _ (hb p)
  calc
    (∑ j, f (σ j) p) = ∑ i ∈ univ.image σ, f i p :=
      (sum_image (f := fun i => f i p) σ.injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Counts congruent to three modulo six need one more unit than the ceiling. -/
theorem sharp_all_counts (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    {d : ℕ} (hd : Even d)
    (hs : ∀ k, CoreCover R k ↔ Even k ∨ d ≤ k)
    (hfour : 3 ∈ edgeLoads R 4)
    {m : ℕ} (hm : m + 2 ≤ 3 * d) :
    IsLeast (edgeLoads R m) ((2 * m + 2) / 3 + if m % 6 = 3 then 1 else 0) := by
  let t := m / 6
  have ht : 6 * t ≤ m ∧ m < 6 * t + 6 := by dsimp [t]; omega
  have he := Nat.even_iff.mp hd
  have hbase : 4 * t ∈ edgeLoads R (6 * t) := by
    have h : 2 * (2 * t) ∈ edgeLoads R (3 * (2 * t)) :=
      (hs (2 * t)).mpr (.inl (even_two_mul _))
    rwa [← mul_assoc, ← mul_assoc] at h
  have hf := edgeLoads_full R hR h4
  have hsix : 4 ∈ edgeLoads R 6 := (hs 2).mpr (.inl (by decide))
  have hfive := edgeLoads_fewer R hsix (show 5 ≤ 6 by decide)
  constructor
  · by_cases h : m ≤ 6 * t + 3
    · have htop := edgeLoads_add R hbase (hf (m - 6 * t))
      rw [show 6 * t + (m - 6 * t) = m by omega] at htop
      apply edgeLoads_mono R htop
      split <;> omega
    by_cases h' : m = 6 * t + 4
    · have htop := edgeLoads_add R hbase hfour
      rw [← h'] at htop
      apply edgeLoads_mono R htop
      omega
    have htop := edgeLoads_add R hbase hfive
    rw [show 6 * t + 5 = m by omega] at htop
    apply edgeLoads_mono R htop
    omega
  intro b hb
  have bad {k c : ℕ} (hk : k < d) (ho : k % 2 = 1)
      (hc : c ∈ edgeLoads R (3 * k)) : 2 * k + 1 ≤ c := by
    have h := (sharp_edge_loads R hR h4 hd hs hk).2 hc
    rwa [ho] at h
  by_cases h : m ≤ 6 * t + 3
  · have hlow := edgeLoads_add R hb (hf (6 * t + 3 - m))
    rw [show m + (6 * t + 3 - m) = 3 * (2 * t + 1) by omega] at hlow
    have := bad (by omega) (by omega) hlow
    split <;> omega
  by_cases h' : m = 6 * t + 4
  · have hlow := edgeLoads_fewer R hb (show 3 * (2 * t + 1) ≤ m by omega)
    have := bad (by omega) (by omega) hlow
    split <;> omega
  have hlow := edgeLoads_add R hb hfour
  rw [show m + 4 = 3 * (2 * t + 3) by omega] at hlow
  have := bad (by omega) (by omega) hlow
  split <;> omega

#print axioms sharp_all_counts

end RailBridge.Subdivision
