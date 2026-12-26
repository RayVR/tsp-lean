import InflatedEdges

/-!
# Parity of color states on inflated paths

Each selected color state has even degree at each vertex.
The full set of inflated edges also has even degree at each vertex.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
    {r : V} {L : I → List V} {R : Equiv.Perm (I × Bool)}
    {D : Finset I} {S H : Finset (I × Bool)}

theorem inflated_even (r : V) (hL : ∀ i, 2 ≤ (L i).length)
    (ho : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1) :
    EvenState (inflated r L R) (pathColor L D S) := by
  classical
  intro f
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [pathColor, sum_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, inflated]
  have hleft :
      (∑ j : I × Bool,
        if j ∈ S then f (portCity r L j) + f (portCity r L (R j)) else 0) =
      ∑ i ∈ Dᶜ, (f ((L i).headD r) + f ((L i).getLast?.getD r)) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter,
      factor_parity R S D ho (fun p => f (portCity r L p))]
    rfl
  have hright :
      (∑ e : RailEdge L × Bool,
        if e.1.1 ∉ D ∧ e.2 = false then
          f (railEnds L e.1).1 + f (railEnds L e.1).2
        else 0) =
      ∑ i ∈ Dᶜ, (f ((L i).headD r) + f ((L i).getLast?.getD r)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.true_eq_false, and_false, ↓reduceIte,
      and_true, zero_add]
    simpa only [mem_compl] using sum_railEdges_parity L f (fun i => Nat.le_of_succ_le (hL i)) r Dᶜ
  rw [hleft, hright, htwo]

omit [DecidableEq I] in
theorem inflated_even_all (r : V) (L : I → List V) (R : Equiv.Perm (I × Bool)) :
    EvenState (inflated r L R) univ := by
  intro f
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [Fintype.sum_sum_type]
  simp only [inflated, Sum.elim_inl, Sum.elim_inr]
  have hleft :
      (∑ j : I × Bool, (f (portCity r L j) + f (portCity r L (R j)))) = 0 := by
    rw [sum_add_distrib, Equiv.sum_comp R (fun j => f (portCity r L j)), htwo]
  have hright :
      (∑ e : RailEdge L × Bool,
        (f (railEnds L e.1).1 + f (railEnds L e.1).2)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, htwo, sum_const_zero]
  rw [hleft, hright, add_zero]

#print axioms inflated_even
#print axioms inflated_even_all

end
end RailBridge
