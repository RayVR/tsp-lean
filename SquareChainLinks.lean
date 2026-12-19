import SquareChain

/-!
# Row links along a chain

At a square with two cross edges, equality on one row implies equality on the other.
One repair therefore gives all row links in a matched chain.
-/

namespace RailBridge.Subdivision

variable {B : Type} {n : ℕ}

theorem chain_links (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (F : (B × Fin n) × Bool → Bool) (M : B → Bool)
    (hterm : ∀ p : B × Bool, M p.1 = false →
      F (chainPerm hn R (chainEnd hn p)) =
        F (chainPerm hn R (chainPerm hn R (chainEnd hn p))))
    (hlocal : ∀ (b : B) (s : ℕ) (hs : s + 1 < n), M b = false →
      F ((b, ⟨s, by omega⟩), true) = F ((b, ⟨s + 1, hs⟩), false))
    (htrans : ∀ p : (B × Fin n) × Bool, M p.1.1 = true →
      (F (chainPerm hn R p) = F (chainPerm hn R (chainPerm hn R p)) ↔
       F (chainPerm hn R (twin p)) = F (chainPerm hn R (chainPerm hn R (twin p)))))
    (hrepair : ∀ b, M b = true → ∃ k : Fin n,
      F (chainPerm hn R ((b,k),true)) = F (chainPerm hn R (chainPerm hn R ((b,k),true)))) :
    ∀ p, F p = F (chainPerm hn R p) := by
  let a := chainPerm hn R
  let E := fun p => F (a p) = F (a (a p))
  have hstep (b : B) (s : ℕ) (hs : s + 1 < n) :
      E ((b, ⟨s, by omega⟩), true) ↔ E ((b, ⟨s + 1, hs⟩), false) := by
    obtain ⟨hu, hz⟩ := chainPerm_step hn R b s hs
    simp only [E, a, hu, hz, eq_comm]
  have matched (b : B) (hm : M b = true) (k : Fin n) :
      E ((b, k), true) ↔ E ((b, ⟨0, by omega⟩), true) := by
    have aux (s : ℕ) (h : s < n) :
        E ((b, ⟨s, h⟩), true) ↔ E ((b, ⟨0, by omega⟩), true) := by
      induction s with
      | zero => exact Iff.rfl
      | succ s ih =>
        exact (htrans ((b, ⟨s + 1, h⟩), true) hm).trans
          ((hstep b s h).symm.trans (ih (by omega)))
    exact aux k.val k.isLt
  have he (p) : E p := by
    cases hm : M p.1.1
    · obtain ⟨p, rfl⟩ | ⟨b,s,hs,h⟩ := chainMark_cases hn p
      · exact hterm p hm
      obtain ⟨hu, hz⟩ := chainPerm_step hn R b s hs
      rcases h with rfl | rfl <;> simp only [E, a, hu, hz]
      · exact (hlocal b s hs hm).symm
      · exact hlocal b s hs hm
    obtain ⟨⟨b,k⟩,e⟩ := p
    obtain ⟨j, hj⟩ := hrepair b hm
    have h := (matched b hm k).mpr ((matched b hm j).mp hj)
    cases e
    · exact (htrans ((b,k),false) hm).mpr h
    · exact h
  intro p
  simpa only [E, a, Equiv.apply_symm_apply] using he (a.symm p)

#print axioms chain_links

end RailBridge.Subdivision
