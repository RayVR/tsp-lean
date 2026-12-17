import ArmBudget
import LightTriangle
import NeutralArms

/-!
# Equal leaves in a large counterexample

For a fixed denominator, a violated inequality has a small error budget.
A vertex with a low average triangle charge belongs to a large cell.
All leaves in that cell have the same length and internal position.
-/

namespace HalfCuts
open FractionalCuts Finset
noncomputable section

theorem neutral_cell {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (hn : 4 ≤ Fintype.card V) (hsize : 18 * (k-1) ≤ Fintype.card V)
    (L : Multiset (Finset V)) (hl : L.card < 3 * (k-1))
    (q : V → ℕ) (hq : ∀ v, q v < 2*k)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hfail : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) <
      (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    ∃ (S : Finset V) (v : V), v ∈ S ∧ 4 ≤ S.card ∧ 2 < tripleMass U S ∧
      k ∣ q v ∧ ∀ w ∈ S, q v = q w ∧ lengthSum L v w = 0 := by
  let D := lengthSum L
  let H := fun a b => armError k q D a b + D a b
  let A := fun a b => (H a b : ℝ)
  let S := fun a => univ.filter fun b => q a = q b ∧ D a b = 0
  have hz (a : V) : D a a = 0 := by simp [D,lengthSum,across]
  have hs (a : V) : a ∈ S a := by simp [S,hz]
  have hn' : 18 * ((k-1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsize
  have hcost : 9 * objective A (used U) < 4 * (Fintype.card V : ℝ) := by
    have hh : objective A (used U) < 8 * ((k-1 : ℕ) : ℝ) :=
      arm_budget hu.feasible hk q D he L.card hl hfail
    linarith
  have hlight (a b c : V) (h : A a b + A a c + A b c < 2) :
      k ∣ q a ∧ b ∈ S a ∧ c ∈ S a := by
    have h' : H a b + H a c + H b c < 2 := by unfold A at h; exact_mod_cast h
    obtain ⟨ht,hb,hc,h1,h2⟩ := neutral_arms hk q hq D he h'
    exact ⟨ht,mem_filter.mpr ⟨mem_univ _,hb.symm,h1⟩,
      mem_filter.mpr ⟨mem_univ _,hc.symm,h2⟩⟩
  obtain ⟨a,hcard,hm,b,c,_,_,_,h⟩ := light_triangle hu A
    (fun _ _ => Nat.cast_nonneg _) hn hcost S hs
    (fun a b c _ _ _ h => (hlight a b c h).2)
  refine ⟨S a,a,hs a,hcard,hm,?_,fun _ hw => (mem_filter.mp hw).2⟩
  exact (hlight a b c h).1

#print axioms neutral_cell
end
end HalfCuts
