import SquareAuxiliary
import RegularGraphPoint

/-!
# The doubled auxiliary graph

The graph has six edges at each auxiliary vertex. Each initial graph edge has two copies.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

abbrev UnitArc (x : V → V → ℝ) := Σ u : V, UnitEnd x u

def unitArcProof (e : UnitArc x) : 1 ≤ x e.1 e.2.1 := by
  have he := e.2.2
  change e.2.1 ∈ (univ.filter fun w => 1 ≤ x e.1 w) at he
  exact (mem_filter.mp he).2

abbrev AuxEdge (v : I × Bool × Bool → V) (t : T × Fin 3 → V) (x : V → V → ℝ) :=
  UnitArc x ⊕ (I × Bool) ⊕ (Rest v t × Fin 4)

def auxEnds (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) :
    AuxEdge v t x → Aux v t × Aux v t
  | .inl e =>
      let hu : 1 ≤ x e.1 e.2.1 := unitArcProof e
      (auxSlot h hn a e.1 e.2.1 hu,
        auxSlot h hn a e.2.1 e.1 (by simpa only [h.feasible.symm] using hu))
  | .inr (.inl e) => (.inl (.inl e.1, false), .inl (.inl e.1, true))
  | .inr (.inr e) => (.inl (.inr e.1, false), .inl (.inr e.1, true))

theorem auxEnds_loopless (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) :
    ∀ e, (auxEnds h hn a e).1 ≠ (auxEnds h hn a e).2 := by
  intro e
  rcases e with e | e
  · exact unitSlot_ne h hn a (unitArcProof e)
  rcases e with e | e
  · intro he
    exact Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj he))
  · intro he
    exact Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj he))

private theorem unit_tail_square (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v t → ℕ) (i : I) (p : Bool × Bool) :
    (∑ w : UnitEnd x (v (i, p)),
      F (auxSlot h hn a (v (i, p)) w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x (v (i, p)) z) at hw
        exact (mem_filter.mp hw).2))) = F (.inl (.inl i, axis (a i) p)) := by
  have hslot (w : UnitEnd x (v (i, p))) :
      auxSlot h hn a (v (i, p)) w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x (v (i, p)) z) at hw
        exact (mem_filter.mp hw).2) = .inl (.inl i, axis (a i) p) :=
    auxSlot_square h hn a i p w.1 _
  simp_rw [hslot]
  rw [sum_const, card_univ, unitEnd_card_all h hn]
  simp

private theorem unit_tail_triangle (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v t → ℕ) (j : T) (p : Fin 3) :
    (∑ w : UnitEnd x (t (j, p)),
      F (auxSlot h hn a (t (j, p)) w.1 (unitArcProof ⟨t (j,p),w⟩))) = F (.inr j) := by
  simp_rw [auxSlot_triangle]
  rw [sum_const, card_univ, unitEnd_card_all h hn,if_pos (Or.inr (Set.mem_range_self (j,p)))]
  simp

private theorem unit_tail_outside (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v t → ℕ) (u : Rest v t) :
    (∑ w : UnitEnd x u.1,
      F (auxSlot h hn a u.1 w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x u.1 z) at hw
        exact (mem_filter.mp hw).2))) = ∑ b : Bool, F (.inl (.inr u, b)) := by
  have hslot (w : UnitEnd x u.1) :
      auxSlot h hn a u.1 w.1 (by
        have hw := w.2
        change w.1 ∈ (univ.filter fun z => 1 ≤ x u.1 z) at hw
        exact (mem_filter.mp hw).2) = .inl (.inr u, outsideEquiv h hn u w) :=
    auxSlot_outside h hn a u w.1 _
  simp_rw [hslot]
  exact Equiv.sum_comp (outsideEquiv h hn u) (fun b => F (.inl (.inr u, b)))

theorem unit_tail (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v t → ℕ) :
    (∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).1) =
      2 * (∑ i : I, ∑ s : Bool, F (.inl (.inl i, s))) + 3 * (∑ j : T, F (.inr j)) +
        ∑ u : Rest v t, ∑ s : Bool, F (.inl (.inr u, s)) := by
  rw [Fintype.sum_sigma]
  change (∑ u : V, ∑ w : UnitEnd x u,
    F (auxSlot h hn a u w.1 (unitArcProof ⟨u, w⟩))) = _
  rw [h.sum_cities]
  simp_rw [unit_tail_square h hn a F, unit_tail_triangle h hn a F, unit_tail_outside h hn a F]
  simp only [Fintype.sum_prod_type]
  apply congrArg₂ (· + ·) ?_ rfl
  refine congrArg₂ (· + ·) ?_ ?_
  case refine_2 => simp [← mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, axis]
  cases a i <;> simp <;> omega

def reverseUnitArc (h : Mixed v t x) : Equiv.Perm (UnitArc x) where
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

private theorem unit_head (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Aux v t → ℕ) :
    (∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).2) =
      ∑ e : UnitArc x, F (auxEnds h hn a (.inl e)).1 := by
  let G : UnitArc x → ℕ := fun e => F (auxEnds h hn a (.inl e)).1
  have heq (e : UnitArc x) :
      F (auxEnds h hn a (.inl e)).2 = G (reverseUnitArc h e) := by
    rfl
  simp_rw [heq]
  exact Equiv.sum_comp (reverseUnitArc h) G

theorem auxEnds_regular (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (F : Aux v t → ℕ) :
    (∑ e, (F (auxEnds h hn a e).1 + F (auxEnds h hn a e).2)) =
      6 * ∑ z, F z := by
  have haux : (∑ z : Aux v t, F z) =
      (∑ i : I, (F (.inl (.inl i, false)) + F (.inl (.inl i, true)))) +
        (∑ u : Rest v t, (F (.inl (.inr u, false)) + F (.inl (.inr u, true)))) +
        ∑ j : T, F (.inr j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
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
