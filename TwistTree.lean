import TwistWalk
import SquareTree
import RotationSquares

/-!
# Switches with independent orders of the ends

Rows are the direct edges. Columns are the cross edges.
A tree of switches suffices for the two possible orders at each square.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)

def twistCorner (v : V) (j b : Bool) := (sidePort a t (v,j) (b ^^ j)).1

omit [DecidableEq V] in
theorem twist_count (w : V × Bool → ℕ) :
    (∑ v, ∑ j, ∑ b, w (twistCorner a t v j b)) = 2 * ∑ i, w i := by
  have h (p : V × Bool) : (∑ b, w (twistCorner a t p.1 p.2 b)) =
      w (a p) + w (a (a p)) := by
    obtain ⟨v,j⟩ := p
    cases hp : t (v,j) <;> cases j <;>
      simp [twistCorner, sidePort, Fintype.sum_bool, hp,add_comm]
  rw [← Fintype.sum_prod_type (f := fun p => ∑ b, w (twistCorner a t p.1 p.2 b))]
  simp only [h,sum_add_distrib]
  rw [Equiv.sum_comp a (fun i => w (a i)),Equiv.sum_comp, two_mul]

variable (d : V × Bool → I) (ha : ∀ i j, a.SameCycle i j ↔ d i = d j)

omit [Fintype V] [DecidableEq V] in
include ha in
theorem twist_incidence (v : V) (j b : Bool) :
    d (twistCorner a t v j b) = d (v,j) := by
  have he (p) : d (a p) = d p := (ha _ _).mp (Equiv.Perm.SameCycle.rfl.apply_left)
  unfold twistCorner sidePort
  split <;> simp [he]

omit [DecidableEq V] in
include ha in
theorem twist_joined (W : Finset V) (hw : Connected (fun v => (d (v,false), d (v,true))) W) :
    SquareJoined (twistCorner a t) W := by
  intro f hrow hcol i j
  have hf (p : V × Bool) : f p = f (a p) := by
    obtain ⟨⟨v,b⟩,rfl⟩ := a.surjective p
    apply (sidePort_edge a t f (v,b)).mp
    have h := hrow v b
    cases b
    · exact h
    exact h.symm
  obtain ⟨y,rfl⟩ := rotation_constant d a ha f hf
  apply hw y _ (d i) (d j)
  intro v hv
  simpa only [Function.comp_apply, twist_incidence a t d ha] using hcol v hv

include ha in
theorem twist_tree (W : Finset V) (hw : Connected (fun v => (d (v,false), d (v,true))) W) :
    ∃ P ⊆ W, Connected (fun v => (d (v,false), d (v,true))) P ∧
      Connected (squareEnds (twistCorner a t) (fun v => decide (v ∈ P))) univ := by
  obtain ⟨P,hp,hj,hc⟩ := square_tree (twistCorner a t) (twist_count a t) W
    (twist_joined a t d ha W hw)
  refine ⟨P,hp,?_,hc⟩
  intro f hf
  apply hw f
  intro v _
  exact hj (f ∘ d) (by simp only [Function.comp_apply,twist_incidence a t d ha, implies_true])
    (by simpa only [Function.comp_apply,twist_incidence a t d ha] using hf) (v,false) (v,true)

#print axioms twist_tree

end
end RailBridge
