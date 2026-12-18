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

/-- Each vertex is a center of mass one and an endpoint of mass two.
The arm weights at the two ends of an edge can differ. -/
theorem oriented_triple_weights {T : V → V → V → ℝ}
    (hn : ∀ i j k, 0 ≤ T i j k)
    (hs : ∀ i j k, T i j k = T i k j)
    (hd : ∀ i j, T i j j = 0) (hz : ∀ i j, T i i j = 0)
    (hr : ∀ i, ∑ j, used T i j = 2) (hc : ∀ i, ∑ j, used T j i = 2)
    (hsp : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      tripleMass T S ≤ 2 * ((S.card : ℝ) - 2)) :
    TripleWeights (symmetrizeTurns T) := by
  constructor
  · intro v a b
    exact div_nonneg (add_nonneg (add_nonneg (hn v a b) (hn a v b)) (hn b a v))
      (by norm_num)
  · intro v a b
    unfold symmetrizeTurns
    rw [hs v a b,hs a v b,hs b a v]
    ring
  · intro v a b
    unfold symmetrizeTurns
    rw [hs b a v]
    ring
  · intro v a
    simp [symmetrizeTurns,hd,hs a v a,hz]
  · intro v
    have hj : ∑ a, joined T v a = 2 := sum_comm.trans (hc v)
    simp only [used_symmetrizeTurns hs, ← sum_div, sum_add_distrib, hr, hc, hj]
    norm_num
  · intro S ha hb
    rw [tripleMass_symmetrizeTurns]
    exact hsp S ha hb

#print axioms oriented_triple_weights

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
