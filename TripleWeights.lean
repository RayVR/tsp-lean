import SymmetricTriples
import OrientedPay

/-!
# Symmetric weights on triples

Each unordered triple has six orders. Its weight is three times
the entry of the symmetric tensor. The total weight at a vertex
is three. A proper set of s vertices, with s ≥ 2, has internal
weight at most s - 2.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V]

structure TripleWeights (U : V → V → V → ℝ) : Prop where
  nonneg : ∀ v a b, 0 ≤ U v a b
  arms : ∀ v a b, U v a b = U v b a
  centers : ∀ v a b, U v a b = U a v b
  diag : ∀ v a, U v a a = 0
  degree : ∀ v, ∑ a, used U v a = 2
  sparse : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
    tripleMass U S ≤ 2 * ((S.card : ℝ)-2)

namespace TripleWeights
variable {U : V → V → V → ℝ} (h : TripleWeights U)
include h

theorem symmetric (a b : V) : used U a b = used U b a :=
  sum_congr rfl fun v _ => h.centers a b v

theorem joined_eq : joined U = used U := by
  funext a b
  exact sum_congr rfl fun v _ => (h.centers v a b).trans (h.arms a v b)

theorem diagonal (a : V) : used U a a = 0 :=
  sum_eq_zero fun b _ => by rw [h.arms a a b,h.centers a b a,h.diag]

theorem paired [DecidableEq V] : Paired (used U) U := by
  refine ⟨⟨h.nonneg,h.arms,h.diag,?_,?_⟩,fun _ _ => rfl⟩
  · intro v a
    simp
  · intro S hs
    simp [ProtectedCut] at hs

end TripleWeights
end
end FractionalCuts
