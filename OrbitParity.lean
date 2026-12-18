import CapAlternation

/-!
# Equal odd boundaries on two permutations

Use the odd boundary of an edge set in the first permutation.
Each cycle of the second permutation must meet the boundary in an even number of vertices.
Then two complementary subsets of the second have this boundary.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem perm_shared_boundary (a b : Equiv.Perm I) (P : Finset I)
    (h : ∀ f : I → ZMod 2, (∀ i, f i = f (b i)) → (∑ i ∈ P, (f i + f (a i))) = 0) :
    ∃ T Q : Finset I,
      (∀ f : I → ZMod 2, (∑ i ∈ P, (f i + f (a i))) = ∑ i ∈ T, f i) ∧
      ∀ f : I → ZMod 2, ((∑ i ∈ Q, (f i + f (b i))) = ∑ i ∈ T, f i) ∧
        ((∑ i ∈ Qᶜ, (f i + f (b i))) = ∑ i ∈ T, f i) := by
  classical
  let T := symmDiff P (P.map a.toEmbedding)
  have ht (f : I → ZMod 2) : (∑ i ∈ P, (f i + f (a i))) = ∑ i ∈ T, f i := by
    rw [sum_add_distrib, show T = symmDiff P (P.map a.toEmbedding) from rfl,
      sum_symmDiff, sum_map]
    rfl
  have he (i : I) : Even (((univ.filter fun j => b.SameCycle i j) ∩ T).card) := by
    let O := univ.filter fun j => b.SameCycle i j
    let f : I → ZMod 2 := fun j => if j ∈ O then 1 else 0
    have hf (j) : f j = f (b j) := by simp [f, O]
    have hz := h f hf
    rw [ht, show (∑ j ∈ T, f j) = ∑ _ ∈ O ∩ T, (1 : ZMod 2) by
      simp only [f, ← sum_filter]
      congr 1
      ext j
      simp [and_comm]] at hz
    simpa [O, ZMod.eq_zero_iff_even] using hz
  obtain ⟨Q,hq⟩ := perm_boundary b T he
  exact ⟨T,Q,ht,hq⟩

#print axioms perm_shared_boundary

end
end RailBridge
