import SocketUnitCut

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

theorem Mixed.exists_crossing_outside (h : Mixed v t x) {f : V → Bool} {i : I}
    (hf : price x f = 2) (hi : Along (view v f i) d) :
    ∃ a b, 0 < x a b ∧ f a ≠ f b ∧ (a,b) ∉ squareEdges v i := by
  by_contra ha
  push_neg at ha
  have heq (a b : V) : fee f a b * x a b = edgeMask (squareEdges v i) f a b * x a b := by
    by_cases hx : 0 < x a b
    · by_cases hfb : f a = f b
      · simp [fee,hfb,edgeMask]
      · have hm := ha a b hx hfb
        simp [edgeMask,hm]
    · have hxz : x a b = 0 := le_antisymm (le_of_not_gt hx) (h.feasible.nonneg a b)
      simp [hxz]
  have ho : price x f = objective (edgeMask (squareEdges v i) f) x := by
    change objective (fee f) x = objective (edgeMask (squareEdges v i) f) x
    unfold objective
    simp_rw [heq]
  rw [h.objective_squareMask f i,hi.share_eq] at ho
  linarith

theorem Mixed.residual_cap (h : Mixed v t x) {f : V → Bool} {i : I}
    (hf : price x f = 2) (hi : Along (view v f i) d)
    (hu : ∀ a b, 1 ≤ x a b → f a = f b) :
    (∃ j p, j ≠ i ∧ f (v (j,p)) ≠ f (v (j,next p))) ∨
      ∃ j p q, p ≠ q ∧ f (t (j,p)) ≠ f (t (j,q)) := by
  obtain ⟨a,b,hab,hfb,hout⟩ := h.exists_crossing_outside hf hi
  have hlt : x a b < 1 := lt_of_not_ge fun hge => hfb (hu a b hge)
  rcases h.support a b hab hlt with ⟨j,p,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ |
      ⟨j,p,q,hpq,ha,hb⟩
  · left
    have hji : j ≠ i := by
      intro he
      subst j
      apply hout
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨p,mem_univ _,Prod.ext ha.symm hb.symm⟩))
    exact ⟨j,p,hji,ha ▸ hb ▸ hfb⟩
  · left
    have hji : j ≠ i := by
      intro he
      subst j
      apply hout
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p,mem_univ _,Prod.ext ha.symm hb.symm⟩))
    exact ⟨j,p,hji,ha ▸ hb ▸ hfb.symm⟩
  · right
    exact ⟨j,p,q,hpq,ha ▸ hb ▸ hfb⟩

#print axioms Mixed.exists_crossing_outside
#print axioms Mixed.residual_cap

end
end SquareAxes
