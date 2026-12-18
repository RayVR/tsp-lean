import CapPatterns
import RailPoint

/-!
# One or two cycles in the reserve

One edge between two cycles connects the reserve after the deletion of one edge.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem bool_pairs {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

omit [Fintype I] [DecidableEq I] in
private theorem block_colors_connect
    (A B : Equiv.Perm I) (g f : I → Bool)
    (hB : ∀ j, f j = f (B j))
    (hblocks : ∀ h : I → Bool, (∀ j, h j = h (B j)) →
      ∀ j l, g j = g l → h j = h l)
    {i : I} (hgi : g i ≠ g (A i)) (hAi : f i = f (A i)) :
    ∀ j l, f j = f l := by
  intro j l
  have hsame {a b : I} (h : g a = g b) : f a = f b :=
    hblocks f hB a b h
  have hto (a : I) : f a = f i := by
    by_cases hai : g a = g i
    · exact hsame hai
    · have haA : g a = g (A i) := by
        rcases bool_pairs hai hgi with h | h
        · exact (hai h.1).elim
        · exact h.1
      exact (hsame haA).trans hAi.symm
  exact (hto j).trans (hto l).symm

omit [DecidableEq I] in
/-- One missing permutation edge has no effect on connectivity. -/
theorem missing_perm_edge (B : Equiv.Perm I) (f : I → Bool) (e : I)
    (h : ∀ i, i ≠ e → f i = f (B i)) : f e = f (B e) := by
  by_contra he
  have htwo := transition_two B f ⟨e, he⟩
  rw [Finset.sum_eq_single e] at htwo
  · norm_num [he] at htwo
  · intro j _ hj
    simp [h j hj]
  · simp

/-- A cross edge connects the cycles after the removal of one edge. -/
theorem one_edge_connects_after_delete
    (A B : Equiv.Perm I) (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (i e : I) (hi : g i ≠ g (A i)) :
    Connected (capEnds A B)
      (insert (false, i) ((capSet true univ).erase (true, e))) := by
  intro f hf j l
  have hfBoff (a : I) (ha : a ≠ e) : f a = f (B a) := by
    exact hf (true, a) (by simp [mem_capSet, ha])
  have hfB (a : I) : f a = f (B a) := by
    by_cases ha : a = e
    · subst a
      exact missing_perm_edge B f e hfBoff
    · exact hfBoff a ha
  have hfi : f i = f (A i) := hf (false, i) (mem_insert_self _ _)
  exact block_colors_connect A B g f hfB hblocks hi hfi j l

/-- Each part that contains a cross edge connects the full reserve. -/
theorem one_edge_connects_two_blocks
    (A B : Equiv.Perm I) (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (P : Finset I) (i : I) (hiP : i ∈ P) (hi : g i ≠ g (A i)) :
    Connected (capEnds A B) (capSet false P ∪ capSet true univ) := by
  apply connected_mono (one_edge_connects_after_delete A B g hblocks i i hi)
  exact insert_subset (by simp [mem_capSet, hiP]) ((erase_subset _ _).trans subset_union_right)

omit [DecidableEq I] in
theorem two_blocks_cut_four
    (A B : Equiv.Perm I) (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    (hcycleA : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ i, f i = true ∧ f (A i) = false)
    (hfour : 4 ≤ (Finset.univ.filter fun i ↦ g i ≠ g (A i)).card)
    (f : I → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (∑ i, if f i ≠ f (A i) then (1 : ℝ) else 0) +
      ∑ i, if f i ≠ f (B i) then (1 : ℝ) else 0 := by
  by_cases hfB : ∀ i, f i = f (B i)
  · obtain ⟨a, b, hab⟩ := hf
    have habg : g a ≠ g b := by
      intro h
      exact hab (hblocks f hfB a b h)
    have hiff (i j : I) : f i ≠ f j ↔ g i ≠ g j := by
      constructor
      · intro hij hgj
        exact hij (hblocks f hfB i j hgj)
      · intro hij
        intro hfij
        rcases bool_pairs hij habg with h | h
        · exact hab ((hblocks f hfB i a h.1).symm.trans
            (hfij.trans (hblocks f hfB j b h.2)))
        · exact hab ((hblocks f hfB j a h.2).symm.trans
            (hfij.symm.trans (hblocks f hfB i b h.1)))
    have hAeq : (∑ i, if f i ≠ f (A i) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i ↦ g i ≠ g (A i)).card : ℝ) := by
      calc
        (∑ i, if f i ≠ f (A i) then (1 : ℝ) else 0) =
            ∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hfi : f i ≠ f (A i)
              · have hgi := (hiff i (A i)).1 hfi
                simp [hfi, hgi]
              · have hgi : ¬g i ≠ g (A i) := fun h ↦ hfi ((hiff i (A i)).2 h)
                simp [hfi, hgi]
        _ = ((Finset.univ.filter fun i ↦ g i ≠ g (A i)).card : ℝ) := by
          simpa using (Finset.sum_boole (α := ℝ)
            (fun i ↦ g i ≠ g (A i)) (Finset.univ : Finset I))
    have hBzero : (∑ i, if f i ≠ f (B i) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h ↦ h (hfB i))]
    rw [hAeq, hBzero, add_zero]
    exact_mod_cast hfour
  · push_neg at hfB
    obtain ⟨i, hi⟩ := hfB
    have hAchange : ∃ i, f i ≠ f (A i) := by
      obtain ⟨i, hi, hAi⟩ := hcycleA f hf
      exact ⟨i, by simp [hi, hAi]⟩
    have hA := transition_two A f hAchange
    have hB' := transition_two B f ⟨i, hi⟩
    linarith

#print axioms one_edge_connects_two_blocks
#print axioms one_edge_connects_after_delete
#print axioms two_blocks_cut_four

end
end RailBridge
