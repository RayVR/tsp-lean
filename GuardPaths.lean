import VariableGraph

/-!
# Direction on each variable path

On a clean path, each guard has a distinct predecessor and successor.
These are its two neighbors. The two guards adjacent to each position have the same direction.
-/

namespace XorTour
open XorExpansion Node Finset

variable {n : ℕ} {P : Ports n} {b : Eqn n → Bool}
    {D : Finset (Node n)} {R : Node n → Node n → Prop}
    (ha : ∀ u v, R u v → Arc P b u v)
    (ho : ∀ u ∉ D, ∃! v, R u v) (hi : ∀ v ∉ D, ∃! u, R u v)
    (hne : ∀ u ∉ D, ∀ v ∉ D, R u v → ¬ R v u)

/-- The truth value read at the first guard. -/
noncomputable def sense (R : Node n → Node n → Prop) (v : Block n) : Bool := by
  classical
  exact decide (R (prev v 0) (guardNode v 0))

include ha ho hi hne in
theorem guard_orientation (v : Block n) (k : Fin 17)
    (hl : prev v k ∉ D) (hr : post v k ∉ D) (hg : guardNode v k ∉ D) :
    (R (prev v k) (guardNode v k) ∧ R (guardNode v k) (post v k)) ∨
    (R (guardNode v k) (prev v k) ∧ R (post v k) (guardNode v k)) := by
  obtain ⟨x,hx,_⟩ := hi _ hg
  obtain ⟨y,hy,_⟩ := ho _ hg
  have hxin := (guard_in P b v k x).mp (ha _ _ hx)
  have hyout := (guard_out P b v k y).mp (ha _ _ hy)
  rcases hxin with rfl|rfl <;> rcases hyout with rfl|rfl
  · exact (hne _ hl _ hg hx hy).elim
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hy,hx⟩
  · exact (hne _ hr _ hg hx hy).elim

#print axioms guard_orientation
end XorTour
