import SquareAuxiliary
import RegularGraphPoint

/-!
# The doubled auxiliary graph

The graph has six edges at each auxiliary vertex. Each initial graph edge has two copies.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

abbrev UnitArc (x : V → V → ℝ) := Σ u : V, UnitEnd x u

def unitArcProof (e : UnitArc x) : 1 ≤ x e.1 e.2.1 := by
  have he := e.2.2
  change e.2.1 ∈ (univ.filter fun w => 1 ≤ x e.1 w) at he
  exact (mem_filter.mp he).2

abbrev AuxEdge (v : I × Bool × Bool → V) (x : V → V → ℝ) :=
  UnitArc x ⊕ (I × Bool) ⊕ (Outside v × Fin 4)

omit [DecidableEq I] in
def auxEnds (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) :
    AuxEdge v x → Aux v × Aux v
  | .inl e =>
      let hu : 1 ≤ x e.1 e.2.1 := unitArcProof e
      (auxSlot h hn a e.1 e.2.1 hu,
        auxSlot h hn a e.2.1 e.1 (by simpa only [h.feasible.symm] using hu))
  | .inr (.inl e) => ((.inl e.1, false), (.inl e.1, true))
  | .inr (.inr e) => ((.inr e.1, false), (.inr e.1, true))

omit [DecidableEq I] in
theorem auxEnds_loopless (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) :
    ∀ e, (auxEnds h hn a e).1 ≠ (auxEnds h hn a e).2 := by
  intro e
  rcases e with e | e
  · exact unitSlot_ne h hn a (unitArcProof e)
  rcases e with e | e
  · intro he
    exact Bool.false_ne_true (congrArg Prod.snd he)
  · intro he
    exact Bool.false_ne_true (congrArg Prod.snd he)

omit [DecidableEq I] in
private theorem unit_tail_square (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v → ℕ) (i : I) (p : Bool × Bool) :
    (∑ w : UnitEnd x (v (i, p)),
      F (auxSlot h hn a (v (i, p)) w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x (v (i, p)) z) at hw
        exact (mem_filter.mp hw).2))) = F (.inl i, axis (a i) p) := by
  have hslot (w : UnitEnd x (v (i, p))) :
      auxSlot h hn a (v (i, p)) w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x (v (i, p)) z) at hw
        exact (mem_filter.mp hw).2) = (.inl i, axis (a i) p) :=
    auxSlot_square h hn a i p w.1 _
  simp_rw [hslot]
  rw [sum_const, card_univ, unitEnd_card_all h hn]
  simp

omit [DecidableEq I] in
private theorem unit_tail_outside (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v → ℕ) (u : Outside v) :
    (∑ w : UnitEnd x u.1,
      F (auxSlot h hn a u.1 w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x u.1 z) at hw
        exact (mem_filter.mp hw).2))) = ∑ b : Bool, F (.inr u, b) := by
  have hslot (w : UnitEnd x u.1) :
      auxSlot h hn a u.1 w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x u.1 z) at hw
        exact (mem_filter.mp hw).2) = (.inr u, outsideEquiv h hn u w) :=
    auxSlot_outside h hn a u w.1 _
  simp_rw [hslot]
  exact Equiv.sum_comp (outsideEquiv h hn u) (fun b => F (.inr u, b))

omit [DecidableEq I] in
theorem unit_tail (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v → ℕ) :
    (∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).1) =
      2 * (∑ i : I, ∑ s : Bool, F (.inl i, s)) +
        ∑ u : Outside v, ∑ s : Bool, F (.inr u, s) := by
  rw [Fintype.sum_sigma]
  change (∑ u : V, ∑ w : UnitEnd x u,
    F (auxSlot h hn a u w.1 (unitArcProof ⟨u, w⟩))) = _
  rw [sum_cities h]
  simp_rw [unit_tail_square h hn a F, unit_tail_outside h hn a F]
  simp only [Fintype.sum_prod_type]
  apply congrArg₂ (· + ·) ?_ rfl
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, axis]
  cases a i <;> simp <;> omega

omit [DecidableEq I] in
def reverseUnitArc (h : Point v x) : Equiv.Perm (UnitArc x) where
  toFun e := ⟨e.2.1, ⟨e.1, by
    change e.1 ∈ (univ.filter fun z => 1 ≤ x e.2.1 z)
    rw [mem_filter]
    exact ⟨mem_univ _, by simpa only [h.feasible.symm] using unitArcProof e⟩⟩⟩
  invFun e := ⟨e.2.1, ⟨e.1, by
    change e.1 ∈ (univ.filter fun z => 1 ≤ x e.2.1 z)
    rw [mem_filter]
    exact ⟨mem_univ _, by simpa only [h.feasible.symm] using unitArcProof e⟩⟩⟩
  left_inv e := by rcases e with ⟨u, w⟩; rfl
  right_inv e := by rcases e with ⟨u, w⟩; rfl

omit [DecidableEq I] in
private theorem unit_head (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v → ℕ) :
    (∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).2) =
      ∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).1 := by
  let G : UnitArc x → ℕ := fun e => F (auxEnds h hn a (.inl e)).1
  have heq (e : UnitArc x) :
      F (auxEnds h hn a (.inl e)).2 = G (reverseUnitArc h e) := by
    rfl
  simp_rw [heq]
  exact Equiv.sum_comp (reverseUnitArc h) G

omit [DecidableEq I] in
theorem auxEnds_regular (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (F : Aux v → ℕ) :
    (∑ e, (F (auxEnds h hn a e).1 + F (auxEnds h hn a e).2)) =
      6 * ∑ z, F z := by
  have haux : (∑ z : Aux v, F z) =
      (∑ i : I, (F (.inl i, false) + F (.inl i, true))) +
        ∑ u : Outside v, (F (.inr u, false) + F (.inr u, true)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
    ring
  rw [haux, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [sum_add_distrib]
  rw [unit_head h hn a F, ← two_mul, unit_tail h hn a F]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, auxEnds,
    sum_add_distrib]
  ring

#print axioms auxEnds_loopless
#print axioms unit_tail
#print axioms auxEnds_regular

end
end SquareAxes
