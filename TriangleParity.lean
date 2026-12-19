import TriangleWalkBound
import TriangleMatching

/-!
# Rail parity on triangle expansions

At each triangle an even number of ports have odd cap degree.
Equality in the count of even rails gives a perfect matching.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- The rails with even cap degree at the first end. -/
def evenRails (R : Equiv.Perm (I × Bool)) (f : City I n → City I n → ℕ) :
    Finset I := univ.filter fun i => Even (railCapCount R f (i, false))

/-- The two ends give the same test for even rails. -/
theorem evenRails_iff (hl : ∀ i, LocalRailBound R f i) (p : I × Bool) :
    p.1 ∈ evenRails R f ↔ Even (railCapCount R f p) := by
  rcases p with ⟨i,b⟩
  simp only [evenRails, mem_filter, mem_univ, true_and]
  cases b
  · rfl
  · exact (hl i).2.1.symm

omit [Fintype I] in
theorem railCapCount_eq (hR : ∀ p, p.1 ≠ (R p).1)
    (f : City I n → City I n → ℕ) (p : I × Bool) :
    railCapCount R f p =
      f (tip n p) (tip n (R p)) + f (tip n (R.symm p)) (tip n p) := by
  have hp : p ≠ R.symm p := by
    intro h
    have he := congrArg R h
    rw [Equiv.apply_symm_apply] at he
    exact hR p (congrArg Prod.fst he.symm)
  simp [railCapCount, LineCore.side, hp]

omit [Fintype I] in
theorem triangle_cap_even (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (f : City I n → City I n → ℕ) (p : I × Bool) :
    Even (railCapCount R f p + railCapCount R f (R p) +
      railCapCount R f (R (R p))) := by
  have he : R.symm p = R (R p) := R.symm_apply_eq.mpr (htri p).symm
  simp only [railCapCount_eq hR, Equiv.symm_apply_apply, he, htri]
  exact ⟨f (tip n p) (tip n (R p)) + f (tip n (R p)) (tip n (R (R p))) +
    f (tip n (R (R p))) (tip n p), by omega⟩

/-- Each triangle meets an even rail. -/
theorem evenRails_hit (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hl : ∀ i, LocalRailBound R f i)
    (p : I × Bool) : 1 ≤ Hits R (evenRails R f) p := by
  have ht := triangle_cap_even hR htri f p
  rw [Nat.even_add, Nat.even_add] at ht
  unfold Hits
  simp_rw [evenRails_iff hl]
  split_ifs <;> first | decide | tauto

/-- The minimum fraction of even rails is one third. Equality forces a matching. -/
theorem evenRails_count (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hl : ∀ i, LocalRailBound R f i) :
    Fintype.card I ≤ 3 * (evenRails R f).card ∧
    (3 * (evenRails R f).card = Fintype.card I → Matching R (evenRails R f)) := by
  have hp : ∀ p ∈ univ, 1 ≤ Hits R (evenRails R f) p := fun p _ =>
    evenRails_hit hR htri hl p
  have he : ∑ _ : I × Bool, 1 = Fintype.card I * 2 := by simp
  constructor
  · have hs := sum_le_sum hp
    rw [he,hits_sum] at hs
    omega
  · intro h p
    have hs : ∑ _ : I × Bool, 1 = ∑ q, Hits R (evenRails R f) q := by
      rw [he,hits_sum]
      omega
    exact ((sum_eq_sum_iff_of_le hp).mp hs p (mem_univ _)).symm

#print axioms evenRails_count

end

end RailBridge.Subdivision
