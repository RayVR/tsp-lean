import SubtourRows
import IntegralSupport

/-!
# The row multipliers of the subtour relaxation

Use the two signs of the total edge count and one row for each proper
nonempty set. Each ordered pair carries a nonnegative mass.
The two orders give the mass of an undirected edge.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

def rowEntry : (Bool ⊕ {S : Finset V // S.Nonempty ∧ S ≠ univ}) → V × V → ℝ
  | .inl true, _ => 1
  | .inl false, _ => -1
  | .inr S, e => (inside S.val e.1 e.2 : ℝ)

def rowLimit : (Bool ⊕ {S : Finset V // S.Nonempty ∧ S ≠ univ}) → ℝ
  | .inl true => (Fintype.card V : ℝ)
  | .inl false => -(Fintype.card V : ℝ)
  | .inr S => (S.val.card : ℝ) - 1

theorem rows_iff (hn : 3 ≤ Fintype.card V) {z : V × V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    (∀ i, ∑ e, rowEntry i e * z e ≤ rowLimit i) ↔ SubtourFeasible (edgeMass z) := by
  rw [edgeMass_iff hn hz]
  constructor
  · intro h
    have hu := h (.inl true)
    have hl := h (.inl false)
    simp [rowEntry,rowLimit] at hu hl
    exact ⟨le_antisymm hu hl,fun S hs hp => h (.inr ⟨S,hs,hp⟩)⟩
  rintro ⟨ht,hi⟩ (_|S)
  · cases ‹Bool› <;> simp [rowEntry,rowLimit,ht]
  exact hi _ S.property.1 S.property.2

theorem rows_point (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ z : V × V → ℝ, (∀ e, 0 ≤ z e) ∧ ∀ i, ∑ e, rowEntry i e * z e ≤ rowLimit i := by
  let z (e : V × V) := x e.1 e.2 / 2
  have hz (e : V × V) : 0 ≤ z e := div_nonneg (hx.nonneg _ _) (by norm_num)
  have he : edgeMass z = x := by
    funext a b
    simp only [edgeMass,z,hx.symm b a]
    ring
  exact ⟨z,hz,(rows_iff hn hz).mpr (he.symm ▸ hx)⟩

theorem rows_bounded (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e)
    (h : ∀ i, ∑ e, rowEntry i e * z e ≤ 0) (e : V × V) : z e = 0 := by
  have hh := h (.inl true)
  simp [rowEntry] at hh
  exact le_antisymm ((single_le_sum (fun a _ => hz a) (mem_univ e)).trans hh) (hz e)

theorem row_list (y : {S : Finset V // S.Nonempty ∧ S ≠ univ} → ℕ) :
    ∃ L : List (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) ∧
      ∀ f : Finset V → ℕ, ((L.map f).sum : ℝ) = ∑ S, (y S : ℝ) * f S.val := by
  let M := univ.val.bind fun S => Multiset.replicate (y S) S.val
  refine ⟨M.toList,?_,?_⟩
  · intro S hS
    obtain ⟨T,_,ht⟩ := Multiset.mem_bind.mp (Multiset.mem_toList.mp hS)
    rw [(Multiset.mem_replicate.mp ht).2]
    exact T.property
  intro f
  have he : (M.toList.map f).sum = ∑ S, y S * f S.val := by
    calc
      _ = (M.map f).sum := by
        calc
          _ = ((↑M.toList : Multiset (Finset V)).map f).sum := by
            rw [← Multiset.sum_coe (M.toList.map f)]
            rfl
          _ = _ := by rw [Multiset.coe_toList]
      _ = _ := by
        simp only [M,Multiset.map_bind,Multiset.sum_bind,Multiset.map_replicate,
          Multiset.sum_replicate,smul_eq_mul]
        rfl
  exact_mod_cast he

#print axioms rows_iff
#print axioms rows_point
#print axioms rows_bounded
#print axioms row_list
end
end HalfCuts
