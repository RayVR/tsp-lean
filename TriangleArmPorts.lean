import TriangleArmSlots

/-!
# From arms to triangle edges

Bypass the center at each triangle. A single arm with count two needs
no triangle edge. The other cases connect all ports with positive arms.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [DecidableEq I] {R : Equiv.Perm (I × Bool)}
  {D F : Finset I} {A W : Finset (I × Bool)}

private def bypass (a b c : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else if c = 0 then a else if a = 2 ∨ b = 2 then 1 else 0

private theorem bypass_counts (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (h : Even (a + b + c)) :
    bypass a b c + bypass c a b ≤ a ∧ Even (a + (bypass a b c + bypass c a b)) ∧
    (0 < a → 0 < b → 0 < bypass a b c ∨ 0 < bypass b c a ∧ 0 < bypass c a b) := by
  rw [Nat.even_iff] at h
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | decide | contradiction

private theorem arm_parity (hw : ∀ i, i ∉ D ∨ i ∈ F → (i,false) ∈ W ∧ (i,true) ∈ W)
    (p : I × Bool) : Even (armStep D W p) ↔ p.1 ∈ D := by
  by_cases hd : p.1 ∈ D
  · simp only [armStep, hd, ↓reduceIte]
    split <;> decide
  have hp : p ∈ W := by
    obtain ⟨i,b⟩ := p
    cases b
    · exact (hw i (.inl hd)).1
    exact (hw i (.inl hd)).2
  simp [armStep, hd, hp]

/-- Choose actual cap edges with no more than the specified arm counts.
Each port has even degree and all ports are connected. -/
theorem arm_edges (htri : ∀ p, R (R (R p)) = p)
    (h : TrianglePattern R D A F) (hsub : W ⊆ A)
    (hcover : ∀ i, (i,false) ∈ W ∨ (i,true) ∈ W)
    (hw : ∀ i, i ∉ D ∨ i ∈ F → (i,false) ∈ W ∧ (i,true) ∈ W) :
    ∃ b : I × Bool → ℕ, (∀ p, b p + b (R.symm p) ≤ armStep D W p) ∧
      (∀ p, Even (patternBase D W F p.1 + b p + b (R.symm p))) ∧
      (∀ g : I × Bool → Bool,
        (∀ i, 0 < patternBase D W F i → g (i,false) = g (i,true)) →
        (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q) := by
  let t := armStep D W
  let b := fun p => bypass (t p) (t (R p)) (t (R (R p)))
  have ht (p) : t p ≤ 2 := by simp only [t, armStep]; split_ifs <;> decide
  have pos (p) (hp : p ∈ W) : 0 < t p := by
    simp only [t, armStep, if_pos hp]
    split <;> decide
  have hloc (p) :
      b p + b (R.symm p) ≤ t p ∧ Even (t p + (b p + b (R.symm p))) ∧
      (0 < t p → 0 < t (R p) → 0 < b p ∨ 0 < b (R p) ∧ 0 < b (R (R p))) := by
    have hp : Even (t p + t (R p) + t (R (R p))) := by
      rw [Nat.even_add, Nat.even_add, arm_parity hw, arm_parity hw, arm_parity hw]
      have hh := h.hits p
      unfold Hits at hh
      split_ifs at hh <;> tauto
    have hi : R.symm p = R (R p) := R.injective (by rw [R.apply_symm_apply, htri])
    simp only [b, hi, htri]
    exact bypass_counts _ _ _ (ht p) (ht _) (ht _) hp
  refine ⟨b, fun p => (hloc p).1, ?_, ?_⟩
  · intro p
    have hh := (hloc p).2.1
    rw [Nat.even_add, arm_parity hw] at hh
    rw [Nat.add_assoc, Nat.even_add, ← hh]
    by_cases hd : p.1 ∈ D
    · simp only [patternBase, hd, not_true_eq_false, ↓reduceIte]
      split <;> decide
    simp [patternBase, hd]
  intro g hr hc
  have same (p) (hp : p ∈ W) (hq : R p ∈ W) : g p = g (R p) := by
    rcases (hloc p).2.2 (pos _ hp) (pos _ hq) with hh | ⟨h1, h2⟩
    · exact hc _ hh
    have hh := hc _ h2
    rw [htri] at hh
    exact hh.symm.trans (hc _ h1).symm
  let u := fun p => decide ((p ∈ W ∧ g p = true) ∨ (R p ∈ W ∧ g (R p) = true) ∨
    (R (R p) ∈ W ∧ g (R (R p)) = true))
  have hu (p) : u p = u (R p) := by
    simp only [u, htri, decide_eq_decide]
    tauto
  have heq (p) (hp : p ∈ W) : u p = g p := by
    have h1 (hq : R p ∈ W) : g (R p) = g p := (same _ hp hq).symm
    have h2 (hq : R (R p) ∈ W) : g (R (R p)) = g p := by
      simpa only [htri] using same _ hq (by rwa [htri])
    by_cases hq : R p ∈ W <;> by_cases hs : R (R p) ∈ W <;>
      simp [u, hp, hq, hs, h1, h2]
  have keep (i) (hi : i ∉ D ∨ i ∈ F) : u (i,false) = u (i,true) := by
    rw [heq _ (hw i hi).1, heq _ (hw i hi).2]
    apply hr
    rcases hi with hd | hf
    · simp [patternBase, hd]
    simp [patternBase, hf, (h.full i hf).1]
  have reach (p : I × Bool) : ∃ q ∈ A, g p = u q := by
    by_cases hp : p ∈ W
    · exact ⟨p, hsub hp, (heq p hp).symm⟩
    obtain ⟨i,s⟩ := p
    have hb : 0 < patternBase D W F i := by
      cases s <;> simp only [patternBase, hp] <;> split_ifs <;> first | decide | tauto
    cases s
    · have ht := (hcover i).resolve_left hp
      exact ⟨_, hsub ht, (hr i hb).trans (heq _ ht).symm⟩
    have ht := (hcover i).resolve_right hp
    exact ⟨_, hsub ht, (hr i hb).symm.trans (heq _ ht).symm⟩
  intro p q
  obtain ⟨s, hs, hps⟩ := reach p
  obtain ⟨v, hv, hqv⟩ := reach q
  exact hps.trans ((h.connected u hu keep s hs v hv).trans hqv.symm)

#print axioms arm_edges

end RailBridge.Subdivision
