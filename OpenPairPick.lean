import OpenPairCore

/-!
# Root edge selection on paired ports

Two edges start at the root label, and two edges go to the root label.
No edge connects a label to the same label.
Thus, the two sets of two edges are disjoint, and their union has four edges.
One of the two sets has a weight sum that is less than or equal to the weight sum of the other set.
-/

namespace RailBridge.TwoPort
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {r : I}
  {D : Finset I} {S H : Finset (I × Bool)}

def rootEdges (R : Equiv.Perm (I × Bool)) (r : I) :=
  univ.filter fun p => p.1 = r ∨ (R p).1 = r

private def rootOut (r : I) : Finset (I × Bool) :=
  {(r, false), (r, true)}

private def rootIn (R : Equiv.Perm (I × Bool)) (r : I) : Finset (I × Bool) :=
  {R.symm (r, false), R.symm (r, true)}

omit [Fintype I] in
private lemma mem_rootOut_iff (r : I) (p : I × Bool) :
    p ∈ rootOut r ↔ p.1 = r := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [rootOut]

omit [Fintype I] in
private lemma mem_rootIn_iff (R : Equiv.Perm (I × Bool)) (r : I) (p : I × Bool) :
    p ∈ rootIn R r ↔ (R p).1 = r := by
  have h : p ∈ rootIn R r ↔ R p ∈ rootOut r := by
    simp [rootIn, rootOut, Equiv.eq_symm_apply]
  rw [h, mem_rootOut_iff]

private lemma rootEdges_eq_union (R : Equiv.Perm (I × Bool)) (r : I) :
    rootEdges R r = rootOut r ∪ rootIn R r := by
  ext p
  simp [rootEdges, mem_rootOut_iff, mem_rootIn_iff]

omit [Fintype I] in
private lemma rootOut_disjoint_rootIn (hR : ∀ p, p.1 ≠ (R p).1) (r : I) :
    Disjoint (rootOut r) (rootIn R r) := by
  rw [disjoint_left]
  intro p hpOut hpIn
  exact hR p (((mem_rootOut_iff r p).mp hpOut).trans ((mem_rootIn_iff R r p).mp hpIn).symm)

theorem root_card (hR : ∀ p, p.1 ≠ (R p).1) (r : I) : (rootEdges R r).card = 4 := by
  rw [rootEdges_eq_union, card_union_of_disjoint (rootOut_disjoint_rootIn hR r)]
  have hOut : (rootOut r).card = 2 := by
    simp [rootOut]
  have hIn : (rootIn R r).card = 2 := by
    simp [rootIn]
  omega

theorem root_picks (hR : ∀ p, p.1 ≠ (R p).1)
    (r : I) (w : I × Bool → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ K : Finset (I × Bool), (∀ t : Bool, (r,t) ∈ K ∨ R.symm (r,t) ∈ K) ∧
      2 * (∑ p ∈ K, w p) ≤ ∑ p ∈ rootEdges R r, w p := by
  have _ := hw
  have hsum :
      ∑ p ∈ rootEdges R r, w p = (∑ p ∈ rootOut r, w p) + ∑ p ∈ rootIn R r, w p := by
    rw [rootEdges_eq_union, sum_union (rootOut_disjoint_rootIn hR r)]
  by_cases hle : ∑ p ∈ rootOut r, w p ≤ ∑ p ∈ rootIn R r, w p
  · refine ⟨rootOut r, fun t => Or.inl ?_, ?_⟩
    · cases t <;> simp [rootOut]
    · linarith
  · refine ⟨rootIn R r, fun t => Or.inr ?_, ?_⟩
    · cases t <;> simp [rootIn]
    · linarith

#print axioms root_card
#print axioms root_picks

end RailBridge.TwoPort
