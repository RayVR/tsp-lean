import CapColors

/-!
# Equal boundary values in a Petersen fragment

Delete two adjacent vertices of the Petersen graph. The remaining
eight vertices form an eight-cycle with chords from 1 to 5 and 3 to 7.
Every two-bit flow has matching values at ports 0 and 4 and at 2 and 6.
-/

namespace Petersen

open RailBridge.Binary RailBridge.CapWord.Klein

set_option synthInstance.maxSize 4096 in
private theorem pair_order : ∀ a b c d : Tint, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a + b ≠ 0 → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
private theorem same_third : ∀ a b c d : Tint, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a + b ≠ 0 → a + c ≠ 0 → b + c ≠ 0 → a + d ≠ 0 → b + d ≠ 0 → c = d := by
  decide +kernel

/-- The two boundary edges formerly incident to each deleted vertex agree.
The value x i is the third edge at position i of the eight-cycle. -/
theorem equal_ports (z x : Fin 8 → Tint) (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (h : ∀ i, z (i - 1) + z i = x i) (h₁ : x 1 = x 5) (h₃ : x 3 = x 7) :
    x 0 = x 4 ∧ x 2 = x 6 := by
  have hn (i : Fin 8) : z (i - 1) ≠ z i := fun he =>
    hx i (by rw [← h,he,twice])
  have order : (z 0 = z 4 ∧ z 1 = z 5) ∨ (z 0 = z 5 ∧ z 1 = z 4) :=
    pair_order _ _ _ _ (hz 0) (hz 1) (hz 4) (hz 5)
      (by rw [show z 0 + z 1 = x 1 from h 1]; exact hx 1) ((h 1).trans (h₁.trans (h 5).symm))
  have other : (z 2 = z 6 ∧ z 3 = z 7) ∨ (z 2 = z 7 ∧ z 3 = z 6) :=
    pair_order _ _ _ _ (hz 2) (hz 3) (hz 6) (hz 7)
      (by rw [show z 2 + z 3 = x 3 from h 3]; exact hx 3) ((h 3).trans (h₃.trans (h 7).symm))
  have third (a b c d : Fin 8) (hab : z a ≠ z b)
      (hac : z a ≠ z c) (hbc : z b ≠ z c) (had : z a ≠ z d) (hbd : z b ≠ z d) :
      z c = z d :=
    same_third _ _ _ _ (hz a) (hz b) (hz c) (hz d)
      (mt (clear _ _).mp hab) (mt (clear _ _).mp hac) (mt (clear _ _).mp hbc)
      (mt (clear _ _).mp had) (mt (clear _ _).mp hbd)
  have h₀ : z 7 ≠ z 0 := hn 0
  have h₂ : z 1 ≠ z 2 := hn 2
  have h₄ : z 3 ≠ z 4 := hn 4
  have h₆ : z 5 ≠ z 6 := hn 6
  rcases order with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases other with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [← h,← h,← h,← h]
    change z 7 + z 0 = z 3 + z 4 ∧ z 1 + z 2 = z 5 + z 6
    rw [ha,hb,hc,hd]
    exact ⟨rfl,rfl⟩
  · rw [← ha] at h₄
    rw [← hb,← hd] at h₆
    rw [← hc] at h₀
    exact (hn 3 (third 0 1 2 3 (hn 1) h₀.symm h₂ h₄.symm h₆)).elim
  · rw [← hb] at h₄
    rw [← ha,← hc] at h₆
    rw [← hd] at h₀
    exact (hn 3 (third 0 1 2 3 (hn 1) h₆ h₂ h₀.symm h₄.symm)).elim
  · rw [← hb] at h₄
    rw [← ha,← hd] at h₆
    rw [← hc] at h₀
    exact (hn 3 (third 0 1 2 3 (hn 1) h₀.symm h₂ h₆ h₄.symm)).elim

#print axioms equal_ports

end Petersen
