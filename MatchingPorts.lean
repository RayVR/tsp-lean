import AtomicParity
import SplicePoint

namespace OddMatching

open Finset

noncomputable section

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq V]

/-- An atomic matching has one port at its distinguished vertex. -/
theorem Atom.port {x : Option A → Option A → ℝ} (hx : Atom x) :
    ∃ a : A, ∀ b : A, x (some b) none = if a = b then 2 else 0 := by
  obtain ⟨w, hw, hunique⟩ := hx.exists_mate none
  cases w with
  | none =>
      rw [hx.diag none] at hw
      norm_num at hw
  | some a =>
      refine ⟨a, fun b => ?_⟩
      by_cases hab : a = b
      · subst b
        simp [hx.symm, hw]
      · rcases hx.entries (some b) none with hzero | htwo
        · simp [hab, hzero]
        · have hmate : x none (some b) = 2 := by rw [hx.symm]; exact htwo
          have : b = a := Option.some.inj (hunique (some b) hmate)
          exact (hab this.symm).elim

omit [DecidableEq A] in
private theorem Atom.port_sum {x : Option A → Option A → ℝ} (hx : Atom x) :
    ∑ a : A, x (some a) none = 2 := by
  have hrow := hx.row none
  rw [Fintype.sum_option, hx.diag none, zero_add] at hrow
  simpa only [hx.symm] using hrow

omit [DecidableEq A] [DecidableEq B] in
/-- Splicing two atomic matchings gives an atomic matching. -/
theorem Atom.splice {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}
    (hx : Atom x) (hy : Atom y) : Atom (HalfCuts.splice x y) := by
  have hxnone := hx.port_sum
  have hynone := hy.port_sum
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | b) (a' | b') <;>
      simp [HalfCuts.splice, hx.symm, hy.symm, mul_comm]
  · rintro (a | b) <;> simp [HalfCuts.splice, hx.diag, hy.diag]
  · rintro (a | b)
    · rw [Fintype.sum_sum_type]
      simp only [HalfCuts.splice]
      have hrow := hx.row (some a)
      rw [Fintype.sum_option] at hrow
      have heq : ∑ b : B, x (some a) none * y (some b) none / 2 =
          x (some a) none := by
        calc
          _ = x (some a) none * (∑ b : B, y (some b) none) / 2 := by
            ring_nf
            rw [Finset.mul_sum, Finset.sum_mul]
          _ = _ := by rw [hynone]; ring
      rw [heq]
      linarith
    · rw [Fintype.sum_sum_type]
      simp only [HalfCuts.splice]
      have hrow := hy.row (some b)
      rw [Fintype.sum_option] at hrow
      have heq : ∑ a : A, x (some a) none * y (some b) none / 2 =
          y (some b) none := by
        calc
          _ = (∑ a : A, x (some a) none) * y (some b) none / 2 := by
            rw [Finset.sum_mul, Finset.sum_div]
          _ = _ := by rw [hxnone]; ring
      rw [heq]
      linarith
  · rintro (a | b) (a' | b')
    · simpa only [HalfCuts.splice] using hx.entries (some a) (some a')
    · rcases hx.entries (some a) none with hzero | htwo
      · exact Or.inl (by simp [HalfCuts.splice, hzero])
      · rcases hy.entries (some b') none with hzero | htwo'
        · exact Or.inl (by simp [HalfCuts.splice, hzero])
        · exact Or.inr (by simp [HalfCuts.splice, htwo, htwo'])
    · rcases hx.entries (some a') none with hzero | htwo
      · exact Or.inl (by simp [HalfCuts.splice, hzero])
      · rcases hy.entries (some b) none with hzero | htwo'
        · exact Or.inl (by simp [HalfCuts.splice, hzero])
        · exact Or.inr (by simp [HalfCuts.splice, htwo, htwo'])
    · simpa only [HalfCuts.splice] using hy.entries (some b) (some b')

omit [DecidableEq A] [DecidableEq V] in
/-- Relabeling preserves a mixture of atomic matchings. -/
theorem Mixture.relabel {x : V → V → ℝ} (hx : Mixture x) (e : A ≃ V) :
    Mixture (fun a b => x (e a) (e b)) := by
  rcases hx with ⟨I, hI, p, M, hp, hsum, hM, hvalue⟩
  let N : I → A → A → ℝ := fun i a b => M i (e a) (e b)
  refine ⟨I, hI, p, N, hp, hsum, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      exact (hM i).symm (e a) (e b)
    · intro a
      exact (hM i).diag (e a)
    · intro a
      dsimp [N]
      rw [e.sum_comp]
      exact (hM i).row (e a)
    · intro a b
      exact (hM i).entries (e a) (e b)
  · intro a b
    simpa only [N] using hvalue (e a) (e b)

#print axioms Atom.splice
#print axioms Atom.port
#print axioms Mixture.relabel

end
end OddMatching
