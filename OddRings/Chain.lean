import OddRings.Frame

/-!
# The cost of a cut along a chain

Direct the links toward a fixed block. The change in the number of
exposed pins on each link costs at most the size of its cut.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

/-- Charge the two port counts of a selected block to the exterior
ports, all the links and the other blocks. -/
theorem chain_bound {n : ℕ} (l r c : Fin (n+1) → ℕ) (d : Fin n → ℕ)
    (hi : ∀ i, l i ≤ r i + c i ∧ r i ≤ l i + c i)
    (hj : ∀ j, l j.succ ≤ r j.castSucc + d j ∧ r j.castSucc ≤ l j.succ + d j)
    (a : Fin (n+1)) :
    c a + (l a + r a) ≤ (∑ i, c i) + (∑ j, d j) + (l 0 + r (Fin.last n)) := by
  let x (i) := if i ≤ a then l i else 0
  let y (i) := if a ≤ i then r i else 0
  let u (i) := if i < a then r i else 0
  let v (i) := if a < i then l i else 0
  have h (i) : u i + v i + (if i = a then c a + (l a + r a) else 0) ≤
      x i + y i + c i := by
    rcases lt_trichotomy i a with hl|rfl|hr
    · simpa [x,y,u,v,hl,hl.le,not_le.mpr hl,hl.ne,not_lt.mpr hl.le] using (hi i).2
    · simp [x,y,u,v,add_comm]
    simpa [x,y,u,v,hr,hr.le,not_le.mpr hr,hr.ne',not_lt.mpr hr.le] using (hi i).1
  have k (j : Fin n) : x j.succ + y j.castSucc ≤ u j.castSucc + v j.succ + d j := by
    by_cases hl : j.succ ≤ a
    · simpa [x,y,u,v,hl,not_lt.mpr hl,Fin.castSucc_lt_iff_succ_le,Fin.le_castSucc_iff] using (hj j).1
    simpa [x,y,u,v,hl,not_le.mp hl,Fin.castSucc_lt_iff_succ_le,Fin.le_castSucc_iff] using (hj j).2
  have hs := sum_le_sum (s := univ) fun i _ => h i
  have ht := sum_le_sum (s := univ) fun j _ => k j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at hs ht
  rw [Fin.sum_univ_castSucc u,Fin.sum_univ_succ v,Fin.sum_univ_succ x,
    Fin.sum_univ_castSucc y] at hs
  have hu : u (Fin.last n) = 0 := if_neg (not_lt.mpr (Fin.le_last _))
  have hv : v 0 = 0 := if_neg (not_lt.mpr (Fin.zero_le _))
  have hx : x 0 = l 0 := if_pos (Fin.zero_le _)
  have hy : y (Fin.last n) = r (Fin.last n) := if_pos (Fin.le_last _)
  omega

#print axioms chain_bound

end
end RailBridge.OddRing
