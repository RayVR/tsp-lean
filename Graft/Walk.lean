import Spine.Theorem

/-!
# From even counts on the ports to walks on the unit paths
-/

namespace Graft

open Finset RailBridge
open scoped Classical

noncomputable section

open FractionalCuts RailFold RailBridge.Subdivision TourCertificate

theorem walks_of_ports {I E : Type} [Fintype I] [LinearOrder I]
    [BoundedOrder I] [Nontrivial I] [Fintype E]
    (L : I → ℕ) {y : RailFold.BlockCity L → RailFold.BlockCity L → ℝ}
    (hy : SubtourFeasible y) {q : ℕ} (a b : E → I × Bool)
    (he : ∀ u v, (q : ℝ) * y u v =
      (∑ e, edgeInd (Spine.tip L (a e)) (Spine.tip L (b e)) u v) +
        (q : ℝ) * (∑ i, RailFold.pathPart (RailFold.blockPath L i) u v))
    (N : Fin q → Fin 3 → E → ℕ)
    (htot : ∀ e, ∑ t, ∑ r, N t r e = 4)
    (hc : ∀ t r (f : I → Bool),
      (∀ e, 0 < N t r e → f (a e).1 = f (b e).1) → ∀ i j, f i = f j)
    (hp : ∀ t r (f : I → ZMod 2),
      ∑ e, (N t r e : ZMod 2) * (f (a e).1 + f (b e).1) = 0)
    (hv : ∀ t i, (∑ r,
      if (∑ e, (N t r e : ZMod 2) *
        (Spine.hit (i, true) (a e) + Spine.hit (i, true) (b e))) = 0
      then 2 else 1 : ℕ) = 4) : WalkBudget y q := by
  let C := RailFold.BlockCity L
  let S := Spine.Steps L
  let external := fun (t : Fin q) (r : Fin 3) (f : I × Bool → ZMod 2) ↦
    ∑ e, (N t r e : ZMod 2) * (f (a e) + f (b e))
  let copies := fun (t : Fin q) (r : Fin 3) (i : I) ↦
    if external t r (Spine.hit (i, true)) = 0 then 2 else 1
  let g : E ⊕ S → C × C := Sum.elim
    (fun e ↦ (Spine.tip L (a e), Spine.tip L (b e))) (Spine.run L)
  let m : Fin q → Fin 3 → E ⊕ S → ℕ := fun t r ↦
    Sum.elim (N t r) (fun e ↦ copies t r e.1)
  have hexternal (t : Fin q) (r : Fin 3) (f : I × Bool → ZMod 2) :
      external t r f = ∑ i, external t r (Spine.hit (i, true)) *
        (f (i, false) + f (i, true)) := by
    apply Spine.external (external t r)
    · intro u v
      simp only [external, Pi.add_apply, mul_add, sum_add_distrib]
      abel
    · exact hp t r
  have hrow (t : Fin q) (r : Fin 3) : Row g (m t r) := by
    constructor
    · intro f
      rw [Fintype.sum_sum_type]
      change external t r (f ∘ Spine.tip L) +
        ∑ e : S, (copies t r e.1 : ZMod 2) *
          (f (Spine.run L e).1 + f (Spine.run L e).2) = 0
      rw [hexternal]
      rw [Fintype.sum_sigma, ← sum_add_distrib]
      apply sum_eq_zero
      intro i _
      let z := fun j : Fin (L i + 1) ↦ f ⟨i, j⟩
      dsimp only [Spine.tip, Spine.run, Function.comp_apply]
      simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true]
      rw [← mul_sum]
      change external t r (Spine.hit (i, true)) * (z 0 + z (Fin.last _)) +
        (copies t r i : ZMod 2) *
          (∑ j : Fin (L i), (z j.castSucc + z j.succ)) = 0
      rw [Spine.internal]
      have hz : ∀ x w : ZMod 2,
          x * w + ((if x = 0 then 2 else 1 : ℕ) : ZMod 2) * w = 0 := by decide
      exact hz _ _
    · intro f hf
      let z : I → Bool := fun i ↦ f ⟨i, 0⟩
      have hpath (i : I) (j : Fin (L i + 1)) : f ⟨i, j⟩ = z i := by
        induction j using Fin.induction with
        | zero => rfl
        | succ j hj =>
          have hpos : 0 < copies t r i := by
            unfold copies
            split <;> decide
          exact (hf (.inr ⟨i, j⟩) hpos).symm.trans hj
      have hedge (e : E) (heN : 0 < N t r e) : z (a e).1 = z (b e).1 := by
        have heq := hf (.inl e) heN
        change f (Spine.tip L (a e)) = f (Spine.tip L (b e)) at heq
        have ha : f (Spine.tip L (a e)) = z (a e).1 := by
          exact hpath (a e).1 _
        have hb : f (Spine.tip L (b e)) = z (b e).1 := by
          exact hpath (b e).1 _
        exact ha.symm.trans (heq.trans hb)
      have hz := hc t r z hedge
      rintro ⟨i, j⟩ ⟨k, w⟩
      exact (hpath i j).trans ((hz i k).trans (hpath k w).symm)
  apply Spine.budget_bound (g := fun _ => g) hrow
  intro u v
  let c := edgeInd u v
  have hsum (e : E ⊕ S) : (∑ t, ∑ r, (m t r e : ℝ)) =
      Sum.elim (fun _ => (4 : ℝ)) (fun _ => 4 * q) e := by
    cases e with
    | inl e =>
      change (∑ t, ∑ r, (N t r e : ℝ)) = 4
      exact_mod_cast htot e
    | inr e =>
      have h (t : Fin q) : (∑ r, (copies t r e.1 : ℝ)) = 4 := by
        exact_mod_cast (show (∑ r, copies t r e.1) = 4 from hv t e.1)
      simp only [m,Sum.elim_inr,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  have hprice : (∑ t, ∑ r, ∑ e, (m t r e : ℝ) * c (g e).1 (g e).2) =
      4 * (q * objective c y) := by
    unfold c
    rw [Spine.grid_price L he (edgeInd_symm u v)]
    simp_rw [sum_comm (t := (univ : Finset (E ⊕ S))) (s := (univ : Finset (Fin 3)))]
    rw [sum_comm]
    simp only [← sum_mul,hsum,Fintype.sum_sum_type,g,Sum.elim_inl,Sum.elim_inr,← mul_sum]
    ring
  unfold c at hprice
  rw [CutObjectives.objective_edge_value hy.symm] at hprice
  exact hprice.le

#print axioms walks_of_ports

end

end Graft
