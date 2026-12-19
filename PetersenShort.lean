import PetersenRotation
import RailRepeat

/-!
# The Petersen expansion with a short path

The first three members have one break on rail zero and two double traversals.
Each group of six has two breaks on that rail and four single traversals.
The tables give the path counts, cap counts and distances to a root.
A strict decrease of the distance along a positive edge proves connectivity.
-/

namespace Petersen.Short

open Finset RailBridge.Subdivision

noncomputable section

private def atPort (v : Fin 30 → ℕ) (p : Port) : ℕ :=
  v ⟨2 * p.1.val + p.2.toNat, by have := p.1.isLt; cases h : p.2 <;> simp <;> omega⟩

private theorem connected (a : Edge → ℕ) (b d : Port → ℕ)
    (hd : ∀ p : Port, p = (0,false) ∨
      (0 < a p.1 ∧ d (p.1, !p.2) < d p) ∨
      (0 < b p ∧ d (rotor p) < d p) ∨
      (0 < b (rotor.symm p) ∧ d (rotor.symm p) < d p))
    (g : Port → Bool) (ha : ∀ i, 0 < a i → g (i,false) = g (i,true))
    (hb : ∀ p, 0 < b p → g p = g (rotor p)) (p q) : g p = g q := by
  have hg (p) : g p = g (0,false) := by
    induction p using WellFounded.induction (measure d).wf with
    | h p ih =>
      rcases hd p with h | ⟨h,lt⟩ | ⟨h,lt⟩ | ⟨h,lt⟩
      · rw [h]
      · refine Eq.trans ?_ (ih (p.1, !p.2) lt)
        rcases p with ⟨i,t⟩
        cases t
        · exact ha i h
        exact (ha i h).symm
      · exact (hb _ h).trans (ih _ lt)
      · have he := hb _ h
        rw [Equiv.apply_symm_apply] at he
        exact he.symm.trans (ih _ lt)
  exact (hg p).trans (hg q).symm

private def railThree : Fin 3 → Edge → ℕ :=
  ![![2,1,1,1,2,2,1,2,2,1,1,1,1,1,2],
    ![0,2,1,2,1,1,2,1,1,1,1,1,2,2,1],
    ![2,1,2,1,1,1,1,1,1,2,2,2,1,1,1]]

private def capThree : Fin 3 → Port → ℕ :=
  ![atPort ![2,0,1,0,1,0,1,1,1,0,0,1,0,1,1,1,1,1,0,0,1,0,0,0,1,1,1,0,1,1],
    atPort ![0,1,1,1,0,1,1,1,0,2,1,1,1,1,1,0,0,0,1,1,0,1,1,1,1,1,1,1,0,0],
    atPort ![0,1,0,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1]]

private def rankThree : Fin 3 → Port → ℕ :=
  ![atPort ![0,1,8,7,7,7,7,8,9,10,1,2,9,9,6,5,6,5,10,9,3,4,7,6,6,7,4,3,8,8],
    atPort ![0,9,8,7,6,5,4,3,2,1,2,3,9,8,8,8,5,6,4,5,5,6,7,6,7,6,5,4,7,8],
    atPort ![0,1,2,3,4,5,6,7,9,10,10,9,2,3,5,6,6,6,8,7,8,7,4,5,8,8,6,7,6,5]]

private def railSix : Fin 6 → Edge → ℕ :=
  ![![0,1,2,1,1,1,1,1,1,2,2,2,1,1,1],
    ![0,1,1,2,1,1,1,2,1,1,1,1,1,2,2],
    ![1,2,1,2,1,2,1,1,1,1,1,2,2,1,1],
    ![1,2,1,1,2,1,1,1,2,1,2,1,1,1,2],
    ![1,1,2,1,2,1,2,1,1,1,1,1,2,2,1],
    ![1,1,1,1,1,2,2,2,2,2,1,1,1,1,1]]

private def capSix : Fin 6 → Port → ℕ :=
  ![atPort ![1,1,0,1,1,1,0,0,1,1,0,0,1,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1],
    atPort ![1,1,0,0,1,1,1,1,0,1,0,1,1,1,1,1,0,0,1,0,0,0,0,1,1,1,1,1,1,1],
    atPort ![1,1,1,1,0,1,1,1,0,0,1,1,0,0,1,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1],
    atPort ![0,1,1,1,0,0,1,1,1,1,1,0,0,1,1,1,1,1,0,0,1,1,0,0,0,1,1,1,1,1],
    atPort ![0,0,1,1,1,1,0,1,1,1,1,1,1,1,0,0,1,0,0,1,0,1,1,1,1,1,1,1,0,0],
    atPort ![1,0,1,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,1,0,1,0,1,0,1,0,1,0]]

private def rankSix : Fin 6 → Port → ℕ :=
  ![atPort ![0,10,9,8,7,6,5,4,2,1,1,2,9,8,6,5,7,7,3,4,3,4,7,6,5,5,5,4,5,6],
    atPort ![0,10,9,8,6,5,4,3,2,1,1,2,9,8,7,6,5,5,4,5,4,5,6,5,7,7,4,3,6,7],
    atPort ![0,1,2,3,4,5,5,4,3,2,1,2,3,4,4,5,6,6,5,6,3,4,5,5,5,6,4,3,7,6],
    atPort ![0,1,2,3,4,5,4,3,2,1,2,3,3,4,4,5,5,6,3,4,4,5,6,7,6,6,6,5,5,5],
    atPort ![0,1,3,4,5,5,4,3,2,1,2,3,2,3,6,7,6,6,3,4,5,6,4,5,6,5,5,4,5,4],
    atPort ![0,1,3,4,6,7,6,5,3,2,1,2,2,3,5,5,6,5,4,5,3,4,4,5,6,6,4,3,5,4]]

theorem short_budget {k : ℕ} (hk : Odd k) (L : Edge → ℕ) (i : Edge) (hi : L i ≤ k) :
    PortBudget L rotor k := by
  apply Rotation.move_budget i
  refine port_budget_of_odd hk _ _ 0 (by simpa only [Function.comp_apply, Rotation.edgeMove_zero]
    using hi) railThree capThree ?_ ?_ ?_ ?_ ?_ railSix capSix ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Rotation.rotor_symm_eq]
    decide +kernel
  · intro j
    apply connected _ _ (rankThree j)
    simp only [Rotation.rotor_symm_eq]
    revert j
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Rotation.rotor_symm_eq]
    decide +kernel
  · intro j
    apply connected _ _ (rankSix j)
    simp only [Rotation.rotor_symm_eq]
    revert j
    decide +kernel

#print axioms short_budget

end

end Petersen.Short
