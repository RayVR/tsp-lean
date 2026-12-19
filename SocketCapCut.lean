import SocketResidual

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

theorem Mixed.terminal_cut_of_square (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i j : I} {d : Bool} (hf : price x f = 2)
    (hi : Along (view v f i) d) (hji : j ≠ i)
    (hu : ∀ a b, 1 ≤ x a b → f a = f b) (p : Bool × Bool)
    (hp : ∀ q, q ≠ p → view v f j q = !view v f j p)
    (hshare : share (view v f j) = 1) :
    ∃ g : V → Bool, price x g = 2 ∧ Along (view v g i) d ∧
      (∀ k, k ≠ i → ∀ q r, view v g k q = view v g k r) ∧
      (∀ k q r, g (t (k,q)) = g (t (k,r))) ∧
      ∃ u w, 1 ≤ x u w ∧ g u ≠ g w ∧
        ∀ a b, 1 ≤ x a b → g a ≠ g b →
          (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  classical
  let u := v (j,p)
  let g := flipAt f u
  obtain ⟨w,huw,huniq⟩ := h.square_unit_neighbor hn j p
  have hfu : f u = f w := hu u w huw
  have hwu : w ≠ u := by
    intro he
    subst w
    rw [h.feasible.diag_zero] at huw
    norm_num at huw
  have hgw : g u ≠ g w := by
    rw [show g u = !f u by exact flipAt_self f u,
      show g w = f w by exact flipAt_ne f hwu,hfu]
    cases f w <;> decide
  have hgprice : price x g = 2 := by
    rw [price_flipAt h.feasible f u (h.square_cross_sum hn f hu j p hp),hf]
  have hgi : Along (view v g i) d := by
    have he : view v g i = view v f i := by
      funext q
      apply flipAt_ne
      intro hvu
      have hv := h.injective hvu
      exact hji (congrArg Prod.fst hv).symm
    rw [he]
    exact hi
  have hconst : ∀ q r, view v g j q = view v g j r :=
    flip_square_constant h f j p hp
  have hold {a b : V} (hab : 0 < x a b) (hfb : f a ≠ f b) :
      (a,b) ∈ squareEdges v j ∪ squareEdges v i :=
    h.crossing_mem_component f i (squareEdges v j) (h.squareEdges_disjoint hji.symm)
      (by rw [h.objective_squareMask f j,hshare]) hf hi.share_eq hab hfb
  have hcross {a b : V} (hab : 0 < x a b) (hgb : g a ≠ g b) :
      (a,b) ∈ unitEdges u w ∪ squareEdges v i := by
    by_cases ha : a = u
    · subst a
      rcases h.square_support_at hn j p hab with hb | hb | hb
      · have he := huniq b hb
        subst b
        exact mem_union.mpr (Or.inl (by simp [unitEdges]))
      · subst b
        exact (hgb (hconst p (next p))).elim
      · subst b
        exact (hgb (hconst p (previous p))).elim
    by_cases hb : b = u
    · subst b
      have hba : 0 < x u a := by rw [h.feasible.symm]; exact hab
      rcases h.square_support_at hn j p hba with ha' | ha' | ha'
      · have he := huniq a ha'
        subst a
        exact mem_union.mpr (Or.inl (by simp [unitEdges]))
      · subst a
        exact (hgb (hconst (next p) p)).elim
      · subst a
        exact (hgb (hconst (previous p) p)).elim
    have hfa : g a = f a := flipAt_ne f ha
    have hfb' : g b = f b := flipAt_ne f hb
    have hne : f a ≠ f b := by simpa [hfa,hfb'] using hgb
    rcases mem_union.mp (hold hab hne) with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · obtain ⟨q,_,hq⟩ := mem_image.mp hm
        have hc : g a = g b := by
          have hqa : v (j,q) = a := congrArg Prod.fst hq
          have hqb : v (j,next q) = b := congrArg Prod.snd hq
          rw [← hqa,← hqb]
          exact hconst q (next q)
        exact (hgb hc).elim
      · obtain ⟨q,_,hq⟩ := mem_image.mp hm
        have hc : g a = g b := by
          have hqa : v (j,next q) = a := congrArg Prod.fst hq
          have hqb : v (j,q) = b := congrArg Prod.snd hq
          rw [← hqa,← hqb]
          exact hconst (next q) q
        exact (hgb hc).elim
    · exact mem_union.mpr (Or.inr hm)
  exact ⟨g,h.terminal_cut_of_support hn hgprice hgi huw hgw hcross⟩

theorem Mixed.terminal_cut_of_triangle (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {d : Bool} (hf : price x f = 2)
    (hi : Along (view v f i) d) (hu : ∀ a b, 1 ≤ x a b → f a = f b)
    (j : T) (p : Fin 3) (hp : ∀ q, q ≠ p → f (t (j,q)) = !f (t (j,p))) :
    ∃ g : V → Bool, price x g = 2 ∧ Along (view v g i) d ∧
      (∀ k, k ≠ i → ∀ q r, view v g k q = view v g k r) ∧
      (∀ k q r, g (t (k,q)) = g (t (k,r))) ∧
      ∃ u w, 1 ≤ x u w ∧ g u ≠ g w ∧
        ∀ a b, 1 ≤ x a b → g a ≠ g b →
          (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  classical
  let u := t (j,p)
  let g := flipAt f u
  obtain ⟨w,huw,huniq⟩ := h.triangle_unit_neighbor hn j p
  have hfu : f u = f w := hu u w huw
  have hwu : w ≠ u := by
    intro he
    subst w
    rw [h.feasible.diag_zero] at huw
    norm_num at huw
  have hgw : g u ≠ g w := by
    rw [show g u = !f u by exact flipAt_self f u,
      show g w = f w by exact flipAt_ne f hwu,hfu]
    cases f w <;> decide
  have hgprice : price x g = 2 := by
    rw [price_flipAt h.feasible f u (h.triangle_cross_sum hn f hu j p hp),hf]
  have hgi : Along (view v g i) d := by
    have he : view v g i = view v f i := by
      funext q
      apply flipAt_ne
      exact h.apart (i,q) (j,p)
    rw [he]
    exact hi
  have hconst : ∀ q r, g (t (j,q)) = g (t (j,r)) :=
    flip_triangle_constant h f j p hp
  have hnot (q : Fin 3) (hqp : q ≠ p) : f (t (j,q)) ≠ f (t (j,p)) := by
    rw [hp q hqp]
    cases f (t (j,p)) <;> decide
  have hnon : ∃ q r, f (t (j,q)) ≠ f (t (j,r)) := by
    by_cases hp0 : p = 0
    · subst p
      exact ⟨1,0,hnot 1 (by decide)⟩
    · exact ⟨0,p,hnot 0 (Ne.symm hp0)⟩
  have hold {a b : V} (hab : 0 < x a b) (hfb : f a ≠ f b) :
      (a,b) ∈ triangleEdges t j ∪ squareEdges v i :=
    h.crossing_mem_component f i (triangleEdges t j) (h.triangle_square_disjoint j i)
      (h.objective_triangleMask f j hnon) hf hi.share_eq hab hfb
  have hcross {a b : V} (hab : 0 < x a b) (hgb : g a ≠ g b) :
      (a,b) ∈ unitEdges u w ∪ squareEdges v i := by
    by_cases ha : a = u
    · subst a
      rcases h.triangle_support_at hn j p hab with hb | ⟨q,hqp,hb⟩
      · have he := huniq b hb
        subst b
        exact mem_union.mpr (Or.inl (by simp [unitEdges]))
      · subst b
        exact (hgb (hconst p q)).elim
    by_cases hb : b = u
    · subst b
      have hba : 0 < x u a := by rw [h.feasible.symm]; exact hab
      rcases h.triangle_support_at hn j p hba with ha' | ⟨q,hqp,ha'⟩
      · have he := huniq a ha'
        subst a
        exact mem_union.mpr (Or.inl (by simp [unitEdges]))
      · subst a
        exact (hgb (hconst q p)).elim
    have hfa : g a = f a := flipAt_ne f ha
    have hfb' : g b = f b := flipAt_ne f hb
    have hne : f a ≠ f b := by simpa [hfa,hfb'] using hgb
    rcases mem_union.mp (hold hab hne) with hm | hm
    · obtain ⟨q,hq,heq⟩ := mem_image.mp hm
      have hc : g a = g b := by
        have hqa : t (j,q.1) = a := congrArg Prod.fst heq
        have hqb : t (j,q.2) = b := congrArg Prod.snd heq
        rw [← hqa,← hqb]
        exact hconst q.1 q.2
      exact (hgb hc).elim
    · exact mem_union.mpr (Or.inr hm)
  exact ⟨g,h.terminal_cut_of_support hn hgprice hgi huw hgw hcross⟩

#print axioms Mixed.terminal_cut_of_square
#print axioms Mixed.terminal_cut_of_triangle

end
end SquareAxes
