import SquareBits

/-!
# A connection for a matched pair of triangles

One end of the pair has a selected leg. At the other end, the repair supplies
one specified leg if necessary. If the second leg is missing, the repair
connects the two outer labels at the first end.
-/

namespace RailBridge

open Finset

variable {I : Type} [DecidableEq I]

theorem local_triangle_links (R : Equiv.Perm (I × Bool)) (D : Finset I) (u : I × Bool → Bool) (y : I × Bool → Bool) (k : Bool)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hu : ∀ p, u p ≠ u (twin p))
    (hleg : ∀ p : I × Bool, p.1 ∈ D → u p = true → y (R p) ≠ y (R (R p)))
    (g : I × Bool → Bool)
    (hi : ∀ p, y p = true ∨ repairBit R D u y k p = true → g (R p) = g (R (R p)))
    (he : ∀ p : I × Bool, p.1 ∈ D →
      (g (R p) = g (R (R p)) ↔ g (R (twin p)) = g (R (R (twin p))))) :
    ∀ p, g p = g (R p) := by
  have lone (p : I × Bool) (b : Bool)
      (h : y (leg R p b) = true ∨ repairBit R D u y k (leg R p b) = true) :
      g p = g (leg R p (!b)) := by
    have hh := hi _ h
    cases b <;> simpa [leg, htri, eq_comm] using hh
  have all_legs (p : I × Bool) (hp : p.1 ∈ D) (hx : u p = false) :
      g p = g (leg R p k) := by
    have h := leg_recover R D htri hD p hp (!k)
    have hh : g p = g (leg R p (!(!k))) := by
      apply lone p
      by_cases hq : y (leg R p (!k)) = true
      · exact Or.inl hq
      · right
        simp [repairBit, h.1, h.2.1, h.2.2, hx, hq]
    simpa using hh
  have bridge (p : I × Bool) (hp : p.1 ∈ D) (hx : u p = true) :
      g (R p) = g (R (R p)) := by
    have hx' : u (twin p) = false := by
      have h := hu p
      simp [hx] at h
      exact h
    by_cases hy : y (leg R (twin p) k) = true
    · have hl := all_legs (twin p) hp hx'
      have hr := lone (twin p) k (.inl hy)
      apply (he p hp).mpr
      cases k <;> simp [leg] at hl hr
      · exact hl.symm.trans hr
      · exact hr.symm.trans hl
    · apply hi
      right
      simp [repairBit, hp, hx, hy]
  have full (p : I × Bool) (hp : p.1 ∈ D) :
      g p = g (R p) ∧ g p = g (R (R p)) := by
    have hab : g (R p) = g (R (R p)) := by
      cases hx : u p
      · apply (he p hp).mpr
        apply bridge (twin p) hp
        simpa [hx] using hu p
      · exact bridge p hp hx
    suffices hs : g p = g (R p) from ⟨hs, hs.trans hab⟩
    cases hx : u p
    · have hh := all_legs p hp hx
      cases k <;> simp [leg] at hh
      · exact hh
      · exact hh.trans hab.symm
    · have h := hleg p hp hx
      cases ha : y (R p)
      · have hy : y (R (R p)) = true := by simpa [ha] using h
        exact lone p true (.inl hy)
      · exact (lone p false (.inl ha)).trans hab.symm
  intro p
  by_cases hp : p.1 ∈ D
  · exact (full p hp).1
  obtain ⟨hm, hr⟩ := leg_root R D htri hD p hp
  obtain ⟨ha, hb⟩ := full _ hm
  rw [← hr]
  cases legIndex R D p <;> simp only [leg, Bool.false_eq_true, if_false, if_true, htri]
  · exact ha.symm.trans hb
  · exact hb.symm

#print axioms local_triangle_links

end RailBridge
