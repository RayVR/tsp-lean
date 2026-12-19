import MixedAlign
import MixedSingle
import MixedShore

/-!
# Connectivity for walks on triangles and squares

At a matched square, a repair or the cut with one unit edge makes the row score even.
After this step only the optional row of an unmatched square can change.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

variable [Fintype I] [DecidableEq I] [Fintype T] {a : I → Bool}
    {D : V → Bool} {M : I → Bool} (L : Selection v x a)
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (ht : ∀ i, L.r i = i → L.b i = L.c i → Terminal v t x i (a i))

include h hn ht

theorem Selection.coupling : L.Coupling := by
  constructor
  · intro _ _ _ _ st hs
    exact st.mixed_series_equal h hn hs
  intro i hi he J _ E N hw
  obtain ⟨g,_,ha,hc,htri,u,w,hu,hg,honly⟩ := ht i hi he
  exact hw.align_terminal h ha hc htri hu honly
    (fun j => (hw.valid j).terminal_equal h hn ha hc htri hu hg honly)

private theorem Selection.matched_score (st : State v x a D M) (z : Bool) (f : V → Bool)
    (hf : ∀ u w, 0 < L.walk D M z u w → f u = f w)
    (hl : ∀ u w, Link v x u w → (1 ≤ x u w ∨ (D u = false ∧ D w = false)) → f u = f w)
    {i : I} (hi : M i = true) : Even (score v a D f i false) := by
  have hr := L.score_eq h z f hf st
  have hstate (k) : M (L.r k) = M k := by
    by_cases he : L.r k = k
    · rw [he]
    exact st.mixed_series_equal h hn (L.rep he)
  have hp (k) : Even (score v a D f (L.r k) false) ↔ Even (score v a D f k false) := by
    by_cases he : L.r k = k
    · rw [he]
    exact Nat.even_add.mp (h.series_score hn st hl hr (L.rep he))
  have hmi : M (L.r i) = true := (hstate i).trans hi
  apply (hp i).mp
  by_cases hd : L.b (L.r i) = L.c (L.r i)
  · obtain ⟨g,_,ha,hc,htri,u,w,hu,hg,honly⟩ := ht _ (L.fixed h.toFrame i) hd
    have hh := h.terminal_score hn st hl hr ha hc htri hu hg honly
    have hd' : D u = true := (st.terminal_equal h hn ha hc htri hu hg honly).symm.trans hmi
    simpa [hd',bit] using hh
  obtain ⟨k,hk,hrep⟩ := L.repaired h.toFrame z i hd
  rw [hk] at hmi ⊢
  have hmk := (hstate k).symm.trans hmi
  exact (hp k).mpr (L.matched_repair h z f hf st hmk hrep).1

/-- The root can be in a group of triangles with different colors.
The proof only needs equal colors at the two single ports of each such triangle. -/
theorem Selection.constant_squares (st : State v x a D M) (z : Bool)
    (ha : ∀ i, L.r i = i → gap v a D i = false)
    (f : V → Bool) (hf : ∀ u w, 0 < L.walk D M z u w → f u = f w)
    (hl : ∀ u w, Link v x u w → (1 ≤ x u w ∨ (D u = false ∧ D w = false)) → f u = f w)
    (hs : ∀ i u w, L.shore i u = true → Link v x u w → f u = f w) :
    ∀ i p q, view v f i p = view v f i q := by
  apply L.constant_of_one_row h.toFrame hs
  intro i p q hpq
  have hnq {c : Bool} (he : ∀ s b, f (tip v a i s b) = c) : False := by
    have hv (r : Bool × Bool) : view v f i r = c := by
      cases hd : a i
      · simpa [view,tip,corner,hd] using he r.1 r.2
      · simpa [view,tip,corner,hd] using he r.2 r.1
    exact hpq ((hv p).trans (hv q).symm)
  cases hm : M i
  · have hd : f (tip v a i (L.opt i) false) ≠ f (tip v a i (L.opt i) true) :=
      fun he => hnq (L.unmatched_row h z f hf st hm he)
    refine ⟨?_,hd⟩
    intro hri
    apply hd
    apply L.mixed_row h z f hf
    simp [Selection.rowUse,hm,ha i hri,bit]
  have he := L.matched_score h hn ht st z f hf hl hm
  exact (hnq (L.matched_even h z f hf st hm he)).elim

theorem Selection.mixed_connected (st : State v x a D M) (z : Bool)
    (ha : ∀ i, L.r i = i → gap v a D i = false)
    (f : V → Bool) (hnc : PathSubtour.Nonconstant f) :
    ∃ u w, 0 < L.mixedWalk t D M z u w ∧ f u ≠ f w := by
  by_contra! hf
  have hl (u w) (he : Link v x u w) := L.mixed_link h z f hf st he
  have hw (u w) (hp : 0 < L.walk D M z u w) : f u = f w := by
    apply hf u w
    unfold Selection.mixedWalk
    omega
  have he := L.constant_squares h hn ht st z ha f hw (fun u w he _ => hl u w he)
    (fun _ u w _ he => hl u w he)
  have hcut := h.min_row_cut (a := a) ⟨hl,fun i p q _ => he i p q⟩ hnc
  simp [fun i => he i (false,false) (true,true)] at hcut

#print axioms Selection.constant_squares
#print axioms Selection.coupling
#print axioms Selection.mixed_connected

end
end SquareAxes
