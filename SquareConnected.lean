import SquareMinimal
import SquareRowClass
import SquareEntries

/-!
# Each walk connects all cities

A cut that misses the walk must be constant on each row.
One or two cross edges connect the rows.
Thus the cut must be constant on the initial support.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (L : Selection v x a) (h : Point v x)
    {D : V → Bool} {M : I → Bool} (z : Bool)

include h

private theorem Selection.no_change (hn : 3 ≤ Fintype.card V) (active : ∀ i, L.b i ≠ L.c i)
    (st : State v x a D M)
    (ht : ∀ i, L.r i = i → gap v a D i = false) (f : V → Bool)
    (hf : ∀ u w, 0 < L.walk D M z u w → f u = f w) :
    ∀ i s, delta v a f i s = false := by
  have hu (u w) (hw : 1 ≤ x u w) : f u = f w := by
    apply hf
    rw [L.walk_unit h.toFrame z D M u w hw]
    omega
  have hr (i s) (hi : 0 < L.rowUse D M z i s) : delta v a f i s = false := by
    have he := hf (tip v a i s false) (tip v a i s (!false)) (by rwa [L.walk_row h.toFrame])
    change f (tip v a i s false) = f (tip v a i s true) at he
    rw [delta,he,Bool.xor_self]
  have hm (i) (hi : M i = true) : delta v a f i false = delta v a f i true := by
    have he (b) : f (tip v a i false b) = f (tip v a i true b) := by
      apply hf (tip v a i false b) (tip v a i (!false) b)
      rw [L.walk_cross h.toFrame z D M i false b]
      simp [crossUse,hi,bit]
    rw [delta,delta,he,he]
  have hz := L.unmatched_zero h hn st hu hm (fun i hi => hr i _ (by simp [rowUse,hi]))
    (fun i hi he => hr i _ (by simp [rowUse,hi,ht i he,bit]))
  apply L.paired_zero h hn hu _ z active
  · intro i hi
    cases he : M i
    · exact hz i he _
    exact hr i _ (by simp [rowUse,he,hi,bit])
  intro i
  cases he : M i
  · rw [hz i he,hz i he]
  exact hm i he

theorem Selection.connected (hn : 3 ≤ Fintype.card V) (active : ∀ i, L.b i ≠ L.c i)
    (st : State v x a D M)
    (ht : ∀ i, L.r i = i → gap v a D i = false) (f : V → Bool) (hnc : PathSubtour.Nonconstant f) :
    ∃ u w, 0 < L.walk D M z u w ∧ f u ≠ f w := by
  by_contra! hf
  have hd := L.no_change h z hn active st ht f hf
  have hc (i : I) (p q : Bool × Bool) : view v f i p = view v f i q := by
    have hr (s b c : Bool) : f (tip v a i s b) = f (tip v a i s c) := by
      have he := hd i s
      unfold delta at he
      have heq : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
      cases b <;> cases c
      · rfl
      · exact heq _ _ he
      · exact (heq _ _ he).symm
      rfl
    obtain ⟨b,hb⟩ := L.one_cross st i
    have hc : f (tip v a i false b) = f (tip v a i true b) := by
      apply hf (tip v a i false b) (tip v a i (!false) b)
      rwa [L.walk_cross h.toFrame z D M i false b]
    have hk (s t : Bool) : f (tip v a i s t) = f (tip v a i true b) := by
      rw [hr s t b]
      cases s
      · exact hc
      rfl
    have hp (p : Bool × Bool) : view v f i p = f (tip v a i true b) := by
      cases he : a i
      · simpa [view,tip,corner,he] using hk p.1 p.2
      · simpa [view,tip,corner,he] using hk p.2 p.1
    exact (hp p).trans (hp q).symm
  have hu (u w) (hw : 1 ≤ x u w) : f u = f w := by
    apply hf
    rw [L.walk_unit h.toFrame z D M u w hw]
    omega
  have hcut := h.min_row_cut (a := a) ⟨fun u w he => hu u w (h.link_unit he),fun i p q _ => hc i p q⟩ hnc
  simp [fun i => hc i (false,false) (true,true)] at hcut

#print axioms Selection.connected

end
end SquareAxes
