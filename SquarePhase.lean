import ThreeWalks

/-!
# A common phase for two cap pairings

A phase that alternates on the second pairing converts one fixed choice into
a second choice with the same boundary parity.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem square_phase
    (a b : Equiv.Perm (V × Bool))
    (hb : ∀ v j, b (v, j) = a (v, !j))
    (θ : V × Bool → Bool) (hθ : ∀ i, θ (b i) ≠ θ i)
    (s : V → Bool) :
    let P := univ.filter fun i : V × Bool => i.2 = s i.1
    ∃ T Q : Finset (V × Bool),
      (∀ f : V × Bool → ZMod 2,
        (∑ i ∈ P, (f i + f (a i))) = ∑ i ∈ T, f i) ∧
      (∀ f : V × Bool → ZMod 2,
        (∑ i ∈ Q, (f i + f (b i))) = ∑ i ∈ T, f i) := by
  dsimp only
  let P : Finset (V × Bool) := univ.filter fun i => i.2 = s i.1
  let H : Finset (V × Bool) := univ.filter fun i => θ i
  let Q := symmDiff P H
  let T := symmDiff P (P.map a.toEmbedding)
  have hflip (i : V × Bool) : a.symm (b i) = (i.1, !i.2) := by
    calc
      a.symm (b i) = a.symm (a (i.1, !i.2)) := by rw [hb i.1 i.2]
      _ = (i.1, !i.2) := a.symm_apply_apply _
  have hPflip (i : V × Bool) : (i.1, !i.2) ∈ P ↔ i ∉ P := by
    simp only [P, mem_filter, mem_univ, true_and]
    cases hi : i.2 <;> cases hs : s i.1 <;> simp [hi, hs]
  have hHflip (i : V × Bool) : b i ∈ H ↔ i ∉ H := by
    simp only [H, mem_filter, mem_univ, true_and]
    have hne := hθ i
    cases hi : θ i <;> cases hbi : θ (b i) <;> simp [hi, hbi] at hne ⊢
  have hbound : symmDiff Q (Q.map b.toEmbedding) = T := by
    ext j
    let i := b.symm j
    have hj : b i = j := b.apply_symm_apply j
    have himageQ : j ∈ Q.map b.toEmbedding ↔ i ∈ Q := by
      exact mem_map_equiv
    have himageP : j ∈ P.map a.toEmbedding ↔ a.symm j ∈ P := mem_map_equiv
    change j ∈ symmDiff Q (Q.map b.toEmbedding) ↔ j ∈ symmDiff P (P.map a.toEmbedding)
    simp only [mem_symmDiff, himageQ, himageP]
    rw [← hj, hflip, hPflip]
    simp only [Q, mem_symmDiff]
    rw [hHflip]
    by_cases hPi : i ∈ P <;> by_cases hPbi : b i ∈ P <;>
      by_cases hHi : i ∈ H <;> simp [hPi, hPbi, hHi]
  refine ⟨T, Q, ?_, ?_⟩
  · intro f
    rw [sum_add_distrib, show T = symmDiff P (P.map a.toEmbedding) from rfl,
      sum_symmDiff, sum_map]
    rfl
  · intro f
    rw [sum_add_distrib, ← hbound, sum_symmDiff Q (Q.map b.toEmbedding) f, sum_map]
    rfl

#print axioms square_phase

end
end RailBridge
