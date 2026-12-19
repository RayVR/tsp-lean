import SquareAuxGraph

/-!
# Odd cuts of the graph on square rows and triangles

Each edge has an even number of copies. Thus the internal edges
use a multiple of four degrees. An odd shore has boundary size two
modulo four.
-/

namespace SquareAxes

open Finset RailBridge

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)

private theorem units_even (F : Aux v t → Aux v t → ℕ) (hs : ∀ u w, F u w = F w u) :
    Even (∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).1 (auxEnds h hn a (.inl e)).2) := by
  let W (e : UnitArc x) := F (auxEnds h hn a (.inl e)).1 (auxEnds h hn a (.inl e)).2
  let l := Fintype.equivFin V
  let B (e : UnitArc x) := if l e.1 < l e.2.1 then W e else 0
  have he (e : UnitArc x) : W e = B e + B (reverseUnitArc h e) := by
    have hw : W (reverseUnitArc h e) = W e := hs _ _
    have hne := l.injective.ne (unit_ne h (unitArcProof e))
    change W e = (if l e.1 < l e.2.1 then W e else 0) +
      (if l e.2.1 < l e.1 then W (reverseUnitArc h e) else 0)
    rw [hw]
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [if_pos hl,if_neg (not_lt_of_ge hl.le),add_zero]
    rw [if_neg (not_lt_of_ge hl.le),if_pos hl,zero_add]
  refine ⟨∑ e, B e,?_⟩
  change ∑ e, W e = _
  rw [sum_congr rfl (fun e _ => he e),sum_add_distrib,Equiv.sum_comp (reverseUnitArc h) B]

private theorem copies_even (F : Aux v t → Aux v t → ℕ) (hs : ∀ u w, F u w = F w u) :
    Even (∑ e, F (auxEnds h hn a e).1 (auxEnds h hn a e).2) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine (units_even h hn a F hs).add (Even.add ?_ ?_)
  · rw [Fintype.sum_prod_type]
    apply even_sum
    intro i _
    rw [Fintype.sum_bool]
    exact ⟨_,rfl⟩
  rw [Fintype.sum_prod_type]
  apply even_sum
  intro i _
  simp only [Fin.sum_univ_four,auxEnds]
  rw [add_assoc _ _ (F _ _)]
  exact ⟨_,rfl⟩

theorem aux_boundary_small (f : Aux v t → Bool)
    (hf : Odd (∑ u, bit (f u))) (hb : RailBridge.boundary (auxEnds h hn a) f < 6) :
    RailBridge.boundary (auxEnds h hn a) f = 2 := by
  let B (u w : Aux v t) := bit (f u && f w)
  have he (u w : Aux v t) : bit (f u) + bit (f w) = jump (f u) (f w) + 2 * B u w := by
    cases h1 : f u <;> cases h2 : f w <;> simp [B,bit,jump,h1,h2]
  have hr := auxEnds_regular h hn a (fun u => bit (f u))
  simp only [he,sum_add_distrib,← mul_sum] at hr
  obtain ⟨m,hm⟩ := copies_even h hn a B (by intro u w; simp [B,Bool.and_comm])
  obtain ⟨n,hf⟩ := hf
  unfold RailBridge.boundary at hb ⊢
  omega

#print axioms aux_boundary_small

end
end SquareAxes
