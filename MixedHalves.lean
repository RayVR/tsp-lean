import MixedFreedom
import ChordMidpoint

/-!
# Reduction to fixed squares with triangles unchanged

A full alternating change removes one or two squares.
The two signs preserve all triangle edges. The two lists contribute to one common budget.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

variable [Fintype I]

private theorem Mixed.smaller (h : Mixed v t x) {b : I → ℝ}
    (hb : ∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1) (hy : SubtourFeasible (adjust v x b))
    (P : I → Prop) (hp : ∀ i, P i ↔ b i = 0) :
    Mixed (fun p : {i : I // P i} × Bool × Bool => v (p.1.val,p.2)) t (adjust v x b) := by
  refine ⟨h.restrict hy P hp,h.unique,fun _ _ => h.apart _ _,?_,?_⟩
  · intro i p q hpq
    rw [adjust_other b _ _ ?_,h.tri i p q hpq]
    rintro j r (hr | hr)
    · exact h.apart _ _ hr.1.symm
    · exact h.apart _ _ hr.1.symm
  intro u w hu hw
  obtain ⟨hu',hw'⟩ := h.frac_after hu hw
  rcases h.support u w hu' hw' with ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | hh
  · exact .inl ⟨⟨i,(hp i).mpr (h.remains hb hu hw)⟩,p,.inl ⟨rfl,rfl⟩⟩
  · rw [hy.symm] at hu hw
    exact .inl ⟨⟨i,(hp i).mpr (h.remains hb hu hw)⟩,p,.inr ⟨rfl,rfl⟩⟩
  exact .inr hh

theorem Mixed.halve (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (ht : ¬ Rigid v x) :
    ∃ (J : Type) (_ : Fintype J) (w : J × Bool × Bool → V) (y z : V → V → ℝ),
      Fintype.card J < Fintype.card I ∧ Mixed w t y ∧ Mixed w t z ∧
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x ∧ y ≠ x := by
  classical
  obtain ⟨b,hb,⟨i,hi⟩,hf⟩ := h.freedom hn ht
  obtain ⟨hy,hz⟩ := h.adjust_both hb hf
  refine ⟨{l // b l = 0},inferInstance,_,_,_,Fintype.card_subtype_lt hi,
    h.smaller hb hy _ (fun _ => Iff.rfl),?_,h.midpoint b,?_⟩
  · have hc (l) : (-b) l = 0 ∨ (-b) l = 1 ∨ (-b) l = -1 := by
      rcases hb l with he | he | he <;> simp [he]
    exact h.smaller hc hz (fun i => b i = 0) (fun _ => by simp)
  intro he
  have hf' := congrFun (congrFun he (v (i,false,true))) (v (i,next (false,true)))
  rw [adjust_half h.toFrame,h.half] at hf'
  norm_num at hf'
  exact hi (by linarith)

theorem Mixed.covered_of_rigid (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (hc : ∀ {J : Type} [Fintype J] {w : J × Bool × Bool → V} {y : V → V → ℝ},
      Mixed w t y → Rigid w y → ChordLift.Covered y) :
    ChordLift.Covered x := by
  classical
  suffices hs : ∀ n, Fintype.card I ≤ n → ChordLift.Covered x from
    hs _ le_rfl
  intro n
  induction n generalizing I v x with
  | zero =>
    intro h0
    apply hc h
    intro i
    have hh := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    omega
  | succ n ih =>
    intro hm
    by_cases hr : Rigid v x
    · exact hc h hr
    obtain ⟨J,_,w,y,z,hj,hy,hz,he,_⟩ := h.halve hn hr
    have hj' : Fintype.card J ≤ n := by omega
    exact ChordLift.covered_midpoint hy.feasible hz.feasible hn he (ih hy hj') (ih hz hj')

#print axioms Mixed.halve
#print axioms Mixed.covered_of_rigid

end
end SquareAxes
