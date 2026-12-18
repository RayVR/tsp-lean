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

private theorem local_triangle_links (R : Equiv.Perm (I × Bool)) (D : Finset I) (u : I × Bool → Bool) (y : I × Bool → Bool) (k : Bool)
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

theorem paired_squares_connected [Fintype I]
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I) (u : I × Bool → Bool) (y : I × Bool → Bool)
    (q : I × Bool → Bool) (k : Bool)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hu : ∀ p, u p ≠ u (twin p))
    (hleg : ∀ p : I × Bool, p.1 ∈ D → u p = true → y (R p) ≠ y (R (R p)))
    (hq : ∀ p : I × Bool, if p.1 ∈ D then q p = true else q p ≠ q (twin p))
    (hall : Connected (fun j : (I × Bool) × Bool => (j.1, (squareCaps R t j).1)) univ) :
    Connected (fun j : (I × Bool) × Bool => (j.1, (squareCaps R t j).1))
      (squareEdges R t y q ∪ squareEdges R t (repairBit R D u y k) (fun _ => false)) := by
  intro g hg
  have hi (p) (hp : y p = true ∨ repairBit R D u y k p = true) : g (R p) = g (R (R p)) := by
    apply (sidePort_edge R t g p).mp
    simpa using hg (sidePort R t p false) (by simpa using hp)
  have ht (p) (hp : q p = true) :
      g (sidePort R t p true).1 = g (sidePort R t (twin p) false).1 := by
    simpa using hg (sidePort R t p true) (by simp [hp])
  have he (p : I × Bool) (hp : p.1 ∈ D) :
      g (R p) = g (R (R p)) ↔ g (R (twin p)) = g (R (R (twin p))) := by
    have ha := ht p (by simpa [hp] using hq p)
    have hb := ht (twin p) (by simpa [hp] using hq (twin p))
    rw [twin_twin] at hb
    rw [← sidePort_edge R t g p, ← sidePort_edge R t g (twin p), ha, hb, eq_comm]
  have hfix := local_triangle_links R D u y k htri hD hu hleg g hi he
  have hp (p) : g (sidePort R t p false).1 = g (sidePort R t p true).1 :=
    (sidePort_edge R t g p).mpr (hfix _)
  apply hall g
  intro j _
  change g j.1 = g (squareCaps R t j).1
  obtain ⟨p, b, rfl⟩ := sidePort_cases R t j
  cases b
  · rw [squareCaps_left]
    exact hp p
  · rw [squareCaps_right]
    by_cases ha : q p = true
    · exact ht p ha
    have hb : q (twin p) = true := by
      have hs := hq p
      split at hs
      · exact (ha hs).elim
      · simpa [show q p = false by simpa using ha] using hs
    have h := ht (twin p) hb
    rw [twin_twin] at h
    exact (hp p).symm.trans (h.symm.trans (hp (twin p)).symm)

#print axioms paired_squares_connected

end RailBridge
