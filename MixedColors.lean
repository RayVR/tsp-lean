import MixedCounts
import SquareQuotient

/-!
# Local colors of mixed walks

A cut that misses a mixed walk is constant on each positive local edge.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}

/-- The number of unselected vertices with color `true` in one square row. -/
def score (v : I × Bool × Bool → V) (a : I → Bool)
    (D f : V → Bool) (i : I) (s : Bool) : ℕ :=
  ∑ b : Bool, bit (!D (tip v a i s b) && f (tip v a i s b))

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem score_eq_add (D f : V → Bool) (i : I) (s : Bool) :
    score v a D f i s =
      bit (!D (tip v a i s true) && f (tip v a i s true)) +
        bit (!D (tip v a i s false) && f (tip v a i s false)) := by
  rw [score,Fintype.sum_bool]

variable (L : Selection v x a) (h : Mixed v t x)
    {D : V → Bool} {M : I → Bool} (z : Bool) (f : V → Bool)
    (hf : ∀ u w, 0 < L.mixedWalk t D M z u w → f u = f w)

include h hf

private theorem Selection.mixed_tri_constant
    (st : State v x a D M) :
    ∀ i p q, f (t (i,p)) = f (t (i,q)) := by
  apply (st.tri h).constant h.unique f
  intro u w hp
  apply hf u w
  unfold Selection.mixedWalk
  omega

/-- A cut that misses a mixed walk is constant on each link. -/
theorem Selection.mixed_link (st : State v x a D M) {u w : V}
    (hl : Link v x u w) : f u = f w := by
  rcases hl with hu | ⟨hu,ho⟩
  · apply hf
    rw [Selection.mixedWalk,L.walk_unit h.toFrame z D M u w hu]
    omega
  by_cases hw : 1 ≤ x u w
  · apply hf
    rw [Selection.mixedWalk,L.walk_unit h.toFrame z D M u w hw]
    omega
  have hlt : x u w < 1 := lt_of_not_ge hw
  rcases h.support u w hu hlt with hs | ht
  · obtain ⟨i,p,hp⟩ := hs
    have hc : (u = v (i,p) ∧ w = v (i,next p)) ∨
        (w = v (i,p) ∧ u = v (i,next p)) := by
      rcases hp with hp | hp
      · exact .inl hp
      exact .inr ⟨hp.2,hp.1⟩
    exact (ho i p hc).elim
  obtain ⟨i,p,q,hpq,rfl,rfl⟩ := ht
  exact L.mixed_tri_constant h z f hf st i p q

omit hf [Fintype T]

variable (hf' : ∀ u w, 0 < L.walk D M z u w → f u = f w)

include hf'

theorem Selection.mixed_row {i : I} {s : Bool}
    (hp : 0 < L.rowUse D M z i s) :
    f (tip v a i s false) = f (tip v a i s true) := by
  apply hf'
  rw [show L.walk D M z (tip v a i s false) (tip v a i s true) =
      L.rowUse D M z i s by simpa using L.walk_row h.toFrame z D M i s false]
  omega

private theorem Selection.mixed_cross {i : I} {b : Bool}
    (hp : 0 < L.crossUse D M i b) :
    f (tip v a i false b) = f (tip v a i true b) := by
  apply hf'
  rw [show L.walk D M z (tip v a i false b) (tip v a i true b) =
      L.crossUse D M i b by simpa using L.walk_cross h.toFrame z D M i false b]
  omega

/-- The two rows of a square have the same unselected color score. -/
theorem Selection.score_eq (st : State v x a D M) (i : I) :
    score v a D f i false = score v a D f i true := by
  have hr (s : Bool) (hp : 0 < L.rowUse D M z i s) :=
    L.mixed_row h z f hf' hp
  have hc (b : Bool) (hp : 0 < L.crossUse D M i b) :=
    L.mixed_cross h z f hf' hp
  cases hm : M i
  · have hu0 := st.unique_tip hm false
    have hu1 := st.unique_tip hm true
    rw [score_eq_add,score_eq_add]
    cases ho : L.opt i <;>
      cases hd0 : D (tip v a i false false) <;>
      cases hd1 : D (tip v a i true false) <;>
      simp_all [bit,Selection.rowUse,Selection.crossUse,gap]
    all_goals rw [← hr.2,hr.1]
  have hd (s b : Bool) := st.off hm s b
  have hc0 := hc false (by simp [Selection.crossUse,hm,bit])
  have hc1 := hc true (by simp [Selection.crossUse,hm,bit])
  rw [score_eq_add,score_eq_add]
  simp only [hd,Bool.not_false,Bool.true_and]
  rw [hc0,hc1]

/-- In an unmatched square, each row score is the mandatory-row color. -/
theorem Selection.unmatched_score (st : State v x a D M) {i : I}
    (hm : M i = false) (s : Bool) :
    score v a D f i s = bit (f (tip v a i (!(L.opt i)) false)) := by
  have hr := L.mixed_row h z f hf'
    (i := i) (s := !(L.opt i)) (by simp [Selection.rowUse,hm])
  have hu := st.unique_tip hm (!(L.opt i))
  have heq := L.score_eq h z f hf' st i
  have hmandatory : score v a D f i (!(L.opt i)) =
      bit (f (tip v a i (!(L.opt i)) false)) := by
    rw [score_eq_add]
    cases ho : L.opt i <;>
      cases hd0 : D (tip v a i (!(L.opt i)) false) <;>
      simp_all [bit]
  cases ho : L.opt i <;> cases s <;> simp_all

/-- Each vertex of the mandatory row and each unselected vertex has the mandatory color. -/
theorem Selection.unmatched_tip (st : State v x a D M) {i : I}
    (hm : M i = false) {s b : Bool}
    (hs : s = !(L.opt i) ∨ D (tip v a i s b) = false) :
    f (tip v a i s b) = f (tip v a i (!(L.opt i)) false) := by
  have hr := L.mixed_row h z f hf'
    (i := i) (s := !(L.opt i)) (by simp [Selection.rowUse,hm])
  rcases hs with rfl | hs
  · cases b <;> simp_all
  have he := L.unmatched_score h z f hf' st hm s
  have hu := st.unique_tip hm s
  rw [score_eq_add] at he
  cases b <;> cases hd : D (tip v a i s false) <;>
    cases hf0 : f (tip v a i s false) <;>
    cases hf1 : f (tip v a i s true) <;>
    cases hc : f (tip v a i (!(L.opt i)) false) <;>
    simp_all [bit]

/-- If the optional row has one color, all vertices of an unmatched square have that color. -/
theorem Selection.unmatched_row (st : State v x a D M) {i : I}
    (hm : M i = false)
    (hr : f (tip v a i (L.opt i) false) = f (tip v a i (L.opt i) true)) (s b : Bool) :
    f (tip v a i s b) = f (tip v a i (!(L.opt i)) false) := by
  by_cases hs : s = !(L.opt i)
  · exact L.unmatched_tip h z f hf' st hm (.inl hs)
  have hso : s = L.opt i := by
    cases ho : L.opt i <;> cases hs' : s <;> simp_all
  subst s
  have hu := st.unique_tip hm (L.opt i)
  cases hd : D (tip v a i (L.opt i) false)
  · have hb := L.unmatched_tip h z f hf' st hm
      (s := L.opt i) (b := false) (.inr hd)
    cases b
    · exact hb
    exact hr.symm.trans hb
  · have hd' : D (tip v a i (L.opt i) true) = false := by simpa [hd] using hu
    have hb := L.unmatched_tip h z f hf' st hm
      (s := L.opt i) (b := true) (.inr hd')
    cases b
    · exact hr.trans hb
    exact hb

/-- An even score makes each vertex of a matched square have one color. -/
theorem Selection.matched_even (st : State v x a D M) {i : I}
    (hm : M i = true) (he : Even (score v a D f i false)) (s b : Bool) :
    f (tip v a i s b) = f (tip v a i false false) := by
  have hc (b : Bool) := L.mixed_cross h z f hf' (i := i) (b := b) (by
    simp [Selection.crossUse,hm,bit])
  have hd (s b : Bool) := st.off hm s b
  have hc0 := hc false
  have hc1 := hc true
  have he' : Even (bit (f (tip v a i false false)) +
      bit (f (tip v a i false true))) := by
    rw [score_eq_add] at he
    simpa [hd,add_comm] using he
  have hr : f (tip v a i false false) = f (tip v a i false true) := by
    cases h0 : f (tip v a i false false) <;>
      cases h1 : f (tip v a i false true) <;> simp_all [bit]
  cases s <;> cases b <;> simp_all

/-- A repair makes each vertex of a matched square have one color. -/
theorem Selection.matched_repair (st : State v x a D M) {i : I}
    (hm : M i = true) (hr : L.repair z i = true) :
    Even (score v a D f i false) ∧
      ∀ s b, f (tip v a i s b) = f (tip v a i false false) := by
  have hc (b : Bool) := L.mixed_cross h z f hf' (i := i) (b := b) (by
    simp [Selection.crossUse,hm,bit])
  have hw := L.mixed_row h z f hf' (i := i) (s := L.opt i) (by
    simp [Selection.rowUse,hm,hr,bit])
  have hd (s b : Bool) := st.off hm s b
  have hall : ∀ s b, f (tip v a i s b) = f (tip v a i false false) := by
    intro s b
    cases ho : L.opt i <;> cases s <;> cases b <;> simp_all
  refine ⟨?_,hall⟩
  have hs : score v a D f i false = 2 * bit (f (tip v a i false false)) := by
    simp [score,Fintype.sum_bool,hd,hall]
  rw [hs]
  exact even_two_mul _

#print axioms Selection.mixed_link
#print axioms Selection.score_eq
#print axioms Selection.unmatched_score
#print axioms Selection.unmatched_tip
#print axioms Selection.unmatched_row
#print axioms Selection.matched_even
#print axioms Selection.matched_repair

end
end SquareAxes
