import Rungs.Ports

/-!
# A common split of four pins
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

def shift (k : 𝔽) : Use → Use := Option.map (· + k)

theorem shift_twice (k : 𝔽) (s : Use) : shift k (shift k s) = s := by
  cases s <;> simp [shift,add_assoc,twice]

theorem sum_shift (k : 𝔽) (r : Use → ℝ) : ∑ s, r (shift k s) = ∑ s, r s :=
  Equiv.sum_comp (⟨shift k,shift k,shift_twice k,shift_twice k⟩ : Use ≃ Use) r

theorem fee_twice (i : 𝔽) (c : ℝ) :
    (∑ s : Use, if active s i then c else 0) = 2 * c := by
  rw [Fintype.sum_option]
  simp [active,two_mul]

private theorem opposite (p q r : Pin) (hp : p ≠ q) (hr : p ≠ r) (hq : q ≠ r) :
    p.1 ≠ q.1 ∨ p.1 ≠ r.1 := by
  exact (by decide : ∀ a b c : Pin, a ≠ b ∧ a ≠ c ∧ b ≠ c →
    a.1 ≠ b.1 ∨ a.1 ≠ c.1) p q r ⟨hp,hr,hq⟩

private theorem class_of (p q z : Pin) (h : p.1 ≠ q.1) :
    index (p.2+q.2) z = index (p.2+q.2) p ↔ z = p ∨ z = q := by
  revert p q z
  decide

private theorem zero_index (t : 𝔽) (p : Pin) :
    index t p = 0 ↔ p = (false,0) ∨ p = (true,t) := by
  revert t p
  decide

private theorem bit_shift (a b k : 𝔽) (h : a = k ↔ b = 0) : a = b + k := by
  revert a b k
  decide

/-- Each side can select two of the three pairings. Pick a common pairing.
The bit k records which of the two pairs has label zero. -/
theorem align (π : Pin ≃ Pin) :
    ∃ t u k, ∀ s p, mark u (shift k s) (π p) = mark t s p := by
  obtain ⟨t,ht⟩ : ∃ t : 𝔽, (π (false,0)).1 ≠ (π (true,t)).1 := by
    rcases opposite (π (false,0)) (π (true,0)) (π (true,1))
        (by simp) (by simp) (by simp) with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  let u := (π (false,0)).2 + (π (true,t)).2
  let k := index u (π (false,0))
  refine ⟨t,u,k,?_⟩
  intro s p
  have h : index u (π p) = index t p + k := by
    apply bit_shift
    simp only [u,k,class_of _ _ _ ht,Equiv.apply_eq_iff_eq,zero_index]
  cases s <;> simp [mark,shift,active,h]

#print axioms align

end
end RailBridge.Rungs
