import ArmResidue
import CellSplits

/-!
# Tree inequalities on a set of representatives

Each initial vertex must have distance zero from a representative
in the internal tree. Multiple vertices can use the same representative.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem tree_arms {x : V → V → ℝ} (hx : SubtourFeasible x)
    (M : Multiset (Finset V)) (k : ℕ) (q : V → ℕ) (D : V → V → ℕ)
    (hl : ∀ a b, a ≠ b → lengthSum M a b = D a b + q a + q b) :
    objective (treePrice M k) x =
      objective (fun a b => (armPrice k q D a b : ℝ)) x := by
  unfold objective
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst b
    rw [hx.diag_zero a,mul_zero,mul_zero]
  simp only [treePrice,halfDist,hl a b hab,armPrice]

theorem Denominator.arms {x : W → W → ℝ} (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card W) {k : ℕ} (hk : 0 < k) (hr : Denominator k x)
    (L : Multiset (Finset V)) (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (e : W → V)
    (he : ∀ v : V, ∃ w : W, lengthSum L (e w) v = 0) (q : W → ℕ)
    (heven : ∀ a b, Even (lengthSum L (e a) (e b) + q a + q b)) :
    (((L.card + ∑ a, q a) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (fun c d => lengthSum L (e c) (e d)) a b : ℝ)) x := by
  obtain ⟨N,hN,hlen,hcard⟩ := restrict_splits hn L hl e he q
  rw [← hcard,← tree_arms hx N k _ _ hlen]
  apply tree_of_round hx hn hk hr N hN
  intro a b
  by_cases hab : a = b
  · subst b
    simp [lengthSum,across]
  rw [hlen a b hab]
  exact heven _ _

#print axioms Denominator.arms
end
end HalfCuts
