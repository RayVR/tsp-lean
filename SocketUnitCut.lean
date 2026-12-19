import SocketFlip

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

private theorem square_constant_of_next (c : Bool × Bool → Bool)
    (h : ∀ p, c p = c (next p)) : ∀ p q, c p = c q := by
  have h₀ := h (false,false)
  have h₁ := h (false,true)
  have h₂ := h (true,true)
  simp [next] at h₀ h₁ h₂
  intro p q
  have hp : c p = c (false,false) := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b
    · rfl
    · exact h₀.symm
    · exact h₂.symm.trans (h₁.symm.trans h₀.symm)
    · exact h₁.symm.trans h₀.symm
  have hq : c q = c (false,false) := by
    rcases q with ⟨a,b⟩
    cases a <;> cases b
    · rfl
    · exact h₀.symm
    · exact h₂.symm.trans (h₁.symm.trans h₀.symm)
    · exact h₁.symm.trans h₀.symm
  exact hp.trans hq.symm

private theorem unit_not_square (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hu : 1 ≤ x u w) {j : I} (he : (u,w) ∈ squareEdges v j) : False := by
  have hs := h.squareEdges_value j he
  rw [h.unit_value hn hu] at hs
  norm_num at hs

private theorem unit_not_triangle (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hu : 1 ≤ x u w) {j : T} (he : (u,w) ∈ triangleEdges t j) : False := by
  obtain ⟨p,hp,hep⟩ := mem_image.mp he
  have hne := (mem_filter.mp hp).2
  have ha : t (j,p.1) = u := congrArg Prod.fst hep
  have hb : t (j,p.2) = w := congrArg Prod.snd hep
  have ht := h.tri j p.1 p.2 hne
  rw [ha,hb,h.unit_value hn hu] at ht
  norm_num at ht

private theorem other_squares_constant (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {u w : V} (huw : 1 ≤ x u w)
    (hcross : ∀ {a b : V}, 0 < x a b → f a ≠ f b →
      (a,b) ∈ unitEdges u w ∪ squareEdges v i) :
    ∀ j, j ≠ i → ∀ p q, view v f j p = view v f j q := by
  intro j hji
  apply square_constant_of_next
  intro p
  by_contra hp
  have hm := hcross (by rw [h.half]; norm_num) hp
  rcases mem_union.mp hm with hm | hm
  · exact (disjoint_left.mp (h.unit_square_disjoint hn huw j) hm)
      (mem_union.mpr (Or.inl (mem_image.mpr ⟨p,mem_univ _,rfl⟩)))
  · exact (disjoint_left.mp (h.squareEdges_disjoint hji.symm) (mem_union.mpr
      (Or.inl (mem_image.mpr ⟨p,mem_univ _,rfl⟩)))) hm

private theorem triangles_constant (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {u w : V} (huw : 1 ≤ x u w)
    (hcross : ∀ {a b : V}, 0 < x a b → f a ≠ f b →
      (a,b) ∈ unitEdges u w ∪ squareEdges v i) :
    ∀ j p q, f (t (j,p)) = f (t (j,q)) := by
  intro j p q
  by_cases hpq : p = q
  · exact congrArg (fun z => f (t (j,z))) hpq
  by_cases hp : f (t (j,p)) = f (t (j,q))
  · exact hp
  exfalso
  have hxtri : 0 < x (t (j,p)) (t (j,q)) := by rw [h.tri j p q hpq]; norm_num
  have hm := hcross hxtri hp
  rcases mem_union.mp hm with hm | hm
  · simp only [unitEdges,mem_insert,mem_singleton,Prod.ext_iff] at hm
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ht := h.tri j p q hpq
      rw [ha,hb,h.unit_value hn huw] at ht
      norm_num at ht
    · have ht := h.tri j p q hpq
      rw [ha,hb,h.feasible.symm,h.unit_value hn huw] at ht
      norm_num at ht
  · rcases mem_union.mp hm with hm | hm <;> obtain ⟨r,_,hr⟩ := mem_image.mp hm
    · exact h.apart (i,r) (j,p)
        (congrArg Prod.fst hr)
    · exact h.apart (i,next r) (j,p)
        (congrArg Prod.fst hr)

private theorem unique_unit_crossing (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {u w : V}
    (hcross : ∀ {a b : V}, 0 < x a b → f a ≠ f b →
      (a,b) ∈ unitEdges u w ∪ squareEdges v i) :
    ∀ a b, 1 ≤ x a b → f a ≠ f b →
      (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  intro a b hab hfb
  have hpos : 0 < x a b := lt_of_lt_of_le zero_lt_one hab
  have hm := hcross hpos hfb
  rcases mem_union.mp hm with hm | hm
  · simpa [unitEdges,Prod.ext_iff] using hm
  · exact (unit_not_square (t:=t) h hn hab hm).elim

theorem Mixed.terminal_cut_of_support (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {g : V → Bool} {i : I} {d : Bool} (hg : price x g = 2)
    (hi : Along (view v g i) d) {u w : V} (huw : 1 ≤ x u w) (hgw : g u ≠ g w)
    (hcross : ∀ {a b : V}, 0 < x a b → g a ≠ g b →
      (a,b) ∈ unitEdges u w ∪ squareEdges v i) :
    price x g = 2 ∧ Along (view v g i) d ∧
      (∀ j, j ≠ i → ∀ p q, view v g j p = view v g j q) ∧
      (∀ j p q, g (t (j,p)) = g (t (j,q))) ∧
      ∃ a b, 1 ≤ x a b ∧ g a ≠ g b ∧
        ∀ c e, 1 ≤ x c e → g c ≠ g e →
          (c = a ∧ e = b) ∨ (c = b ∧ e = a) :=
  ⟨hg,hi,other_squares_constant h hn huw hcross,
    triangles_constant h hn huw hcross,u,w,huw,hgw,unique_unit_crossing h hn hcross⟩

theorem Mixed.terminal_cut_of_unit (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {d : Bool} (hf : price x f = 2)
    (hi : Along (view v f i) d) {u w : V} (huw : 1 ≤ x u w) (hfw : f u ≠ f w) :
    price x f = 2 ∧ Along (view v f i) d ∧
      (∀ j, j ≠ i → ∀ p q, view v f j p = view v f j q) ∧
      (∀ j p q, f (t (j,p)) = f (t (j,q))) ∧
      ∃ a b, 1 ≤ x a b ∧ f a ≠ f b ∧
        ∀ c e, 1 ≤ x c e → f c ≠ f e →
          (c = a ∧ e = b) ∨ (c = b ∧ e = a) := by
  classical
  have hune : u ≠ w := fun he => hfw (congrArg f he)
  have hobj : objective (edgeMask (unitEdges u w) f) x = 1 := by
    rw [objective_unitMask h.feasible.symm f hune,h.unit_value hn huw]
    simp [fee,hfw]
  have hdj := h.unit_square_disjoint hn huw i
  have hcross {a b : V} (hab : 0 < x a b) (hfb : f a ≠ f b) :
      (a,b) ∈ unitEdges u w ∪ squareEdges v i :=
    h.crossing_mem_component f i (unitEdges u w) hdj hobj hf hi.share_eq hab hfb
  exact ⟨hf,hi,other_squares_constant h hn huw hcross,
    triangles_constant h hn huw hcross,u,w,huw,hfw,unique_unit_crossing h hn hcross⟩

#print axioms Mixed.terminal_cut_of_unit
#print axioms Mixed.terminal_cut_of_support

end
end SquareAxes
