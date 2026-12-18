import CapPatterns
import OneRepair
import SquareBoundary

/-!
# A common parity correction can replace one edge

Move one edge at one square. A cut with no edge from the second
pairing separates the outgoing labels of two or more squares.
One of those squares keeps its first edge across the cut.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

include hb in
theorem square_repair (h2 : TwoExits (fun i => (a.symm i).1))
    (hl : ∀ i, (a i).1 ≠ i.1) (s : V → Bool) (z : V) (Q : Finset (V × Bool)) :
    let F := univ.filter fun i : V × Bool => i.2 = s i.1
    let P := univ.filter fun i : V × Bool => i.2 = s i.1 ∧ i.1 ∉ ({z} : Finset V)
    Connected (capEnds a b) (capSet false F ∪ capSet true F) →
      Connected (capEnds a b) (capSet false P ∪ capSet true F ∪ capSet true Q) ∨
      Connected (capEnds a b) (capSet false P ∪ capSet true F ∪ capSet true Qᶜ) := by
  intro F P h
  apply one_repair (e := (false,z,s z))
  · apply connected_mono h
    rintro ⟨k,v,j⟩ hv
    by_cases hvz : v = z
    · subst v
      cases k <;> simp [mem_capSet, F, P] at hv ⊢ <;> simp [hv]
    · simp [mem_capSet, F, P, hvz] at hv ⊢
      exact hv
  rw [capSet_compl_union]
  intro g he i j
  refine Classical.byContradiction fun hn => ?_
  have hf (u) : g u = g (b u) :=
    he (true,u) (mem_union_right _ (mem_capSet.mpr ⟨rfl,mem_univ _⟩))
  have hz (v) (hv : g (v,false) ≠ g (v,true)) : v = z := by
    refine Classical.byContradiction fun hne => ?_
    have hm : (v,s v) ∈ P := by simp [P,hne]
    have h₁ : g (v,s v) = g (a (v,s v)) :=
      he (false,v,s v) (mem_union_left _ (mem_union_left _ (mem_capSet.mpr ⟨rfl,hm⟩)))
    have h₂ : g (v,!s v) = g (a (v,s v)) := by simpa [hb] using hf (v,!s v)
    have h₃ := h₁.trans h₂.symm
    cases h : s v <;> simp [h] at h₃ <;> exact hv (by first | exact h₃ | exact h₃.symm)
  obtain ⟨u,v,huv,hu,hv⟩ := two_mixed a b hb h2 hl g ⟨i,j,hn⟩ hf
  exact huv ((hz _ hu).trans (hz _ hv).symm)

#print axioms square_repair

end
end RailBridge
