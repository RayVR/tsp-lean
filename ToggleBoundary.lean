import CapAlternation

/-!
# Two cross edges in different parts

On a Hamiltonian cycle, an arc between two labels contains
only the first of their two outgoing edges. If the two labels are
switches in one reserve cycle, the arc can change the boundary.
-/

namespace RailBridge

open Finset
open scoped symmDiff

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Select the complementary choice that excludes the specified edge. -/
theorem avoid_edge (A : Equiv.Perm I)
    (ha : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ a, f a = true ∧ f (A a) = false)
    (T : Finset I) (ht : Even T.card) (j : I) :
    ∃ P : Finset I, j ∉ P ∧ ∀ f : I → ZMod 2,
      (∑ a ∈ P, (f a + f (A a))) = ∑ a ∈ T, f a := by
  obtain ⟨P, hp⟩ := cap_alternation_compl A ha T ht
  by_cases h : j ∈ P
  · exact ⟨Pᶜ, by simp [h], fun f => (hp f).2⟩
  exact ⟨P, h, fun f => (hp f).1⟩

private theorem arc (A : Equiv.Perm I)
    (ha : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ a, f a = true ∧ f (A a) = false)
    {i j : I} (hij : i ≠ j) :
    ∃ R : Finset I, i ∈ R ∧ j ∉ R ∧ ∀ f : I → ZMod 2,
      (∑ a ∈ R, (f a + f (A a))) = f i + f j := by
  obtain ⟨R, hj, hr⟩ := avoid_edge A ha {i, j} (by simp [hij]) j
  have h (f : I → ZMod 2) : (∑ a ∈ R, (f a + f (A a))) = f i + f j := by
    simpa [hij] using hr f
  refine ⟨R, ?_, hj, h⟩
  have hne : R.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hn := h (fun a => if a = i then 1 else 0)
    simp [he, hij.symm] at hn
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, h₁, h₂⟩ := ha (fun a => decide (a ∉ R)) ⟨j, x, by simp [hj, hx]⟩
  have h₁' : a ∉ R := by simpa using h₁
  have h₂' : A a ∈ R := by simpa using h₂
  have htest := h (fun b => if b = A a then 1 else 0)
  by_contra hi
  have hi' : i ≠ A a := fun he => hi (he.symm ▸ h₂')
  have hj' : j ≠ A a := fun he => hj (he.symm ▸ h₂')
  simp [sum_add_distrib, h₁', h₂', hi', hj'] at htest

omit [Fintype I] [DecidableEq I] in
/-- A boundary on a permutation has even cardinality. -/
theorem boundary_even (B : Equiv.Perm I) (T Q : Finset I)
    (hQ : ∀ f : I → ZMod 2, (∑ a ∈ Q, (f a + f (B a))) = ∑ a ∈ T, f a) :
    Even T.card := by
  have h := hQ (fun _ => 1)
  have hz : (1 : ZMod 2) + 1 = 0 := by decide
  simpa [hz, ZMod.eq_zero_iff_even] using h.symm

/-- The two chosen cross edges can go to different parts. -/
theorem toggle_boundary (A B : Equiv.Perm I)
    (ha : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ a, f a = true ∧ f (A a) = false)
    (W T : Finset I) (hsub : Wᶜ ⊆ T)
    (he : ∀ a, Even (((univ.filter fun b => B.SameCycle a b) ∩ T).card))
    {i j : I} (hiW : i ∈ W) (hjW : j ∈ W)
    (hij : i ≠ j) (hBij : B.SameCycle i j) :
    ∃ T' P Q : Finset I, Wᶜ ⊆ T' ∧
      (∀ f : I → ZMod 2, (∑ a ∈ P, (f a + f (A a))) = ∑ a ∈ T', f a) ∧
      (∀ f : I → ZMod 2, (∑ a ∈ Q, (f a + f (B a))) = ∑ a ∈ T', f a) ∧
      i ∈ P ∧ j ∉ P := by
  obtain ⟨Q, hq⟩ := perm_boundary B T he
  have hq' := fun f => (hq f).1
  obtain ⟨P, hjp, hp⟩ := avoid_edge A ha T (boundary_even B T Q hq') j
  by_cases hip : i ∈ P
  · exact ⟨T, P, Q, hsub, hp, hq', hip, hjp⟩
  obtain ⟨R, hir, hjr, hr⟩ := arc A ha hij
  obtain ⟨S, hs⟩ := path_boundary B hij hBij
  refine ⟨T ∆ {i, j}, P ∆ R, Q ∆ S, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha'
    have hne := mem_compl.mp ha'
    have hai : a ≠ i := by rintro rfl; exact hne hiW
    have haj : a ≠ j := by rintro rfl; exact hne hjW
    simp [mem_symmDiff, hsub ha', hai, haj]
  · intro f
    rw [sum_symmDiff, hp, hr, sum_symmDiff]
    simp [hij]
  · intro f
    rw [sum_symmDiff, hq', hs, sum_symmDiff]
    simp [hij]
  · simp [mem_symmDiff, hip, hir]
  · simp [mem_symmDiff, hjp, hjr]

#print axioms toggle_boundary

end
end RailBridge
