import SquareAuxGraph
import SquareStates
import SquareEntries

/-!
# Square states from auxiliary matching labels

At one row, a matching selects the edge to the opposite row or one of two incident unit edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype J]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

def Touch (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (e : AuxEdge v x) (z : Aux v) : Prop :=
  (auxEnds h hn a e).1 = z ∨ (auxEnds h hn a e).2 = z

def UnitSelected (F : Finset (AuxEdge v x)) (u : V) : Prop :=
  ∃ e : UnitArc x, (Sum.inl e : AuxEdge v x) ∈ F ∧ (e.1 = u ∨ e.2.1 = u)

def RowSelected (F : Finset (AuxEdge v x)) (i : I) : Prop :=
  ∃ b : Bool, (Sum.inr (Sum.inl (i, b)) : AuxEdge v x) ∈ F

noncomputable def labelD (F : Finset (AuxEdge v x)) (u : V) : Bool := by
  classical
  exact decide (UnitSelected F u)

noncomputable def labelM (F : Finset (AuxEdge v x)) (i : I) : Bool := by
  classical
  exact decide (RowSelected F i)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype J] in
private theorem corner_axis (d s b : Bool) : axis d (corner d s b) = s := by
  cases d <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype J] in
private theorem eq_corner_of_axis {d s : Bool} (p : Bool × Bool) (hp : axis d p = s) :
    ∃ b, p = corner d s b := by
  rcases p with ⟨p, q⟩
  cases d <;> cases s <;> cases p <;> cases q <;> simp [axis, corner] at hp ⊢

omit [DecidableEq I] [Fintype J] in
theorem selected_unique (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (F : J → Finset (AuxEdge v x))
    (hcover : ∀ j z, ∃! e, e ∈ F j ∧ Touch h hn a e z)
    {j : J} {z : Aux v} {e q : AuxEdge v x}
    (he : e ∈ F j) (hez : Touch h hn a e z)
    (hq : q ∈ F j) (hqz : Touch h hn a q z) : e = q := by
  obtain ⟨r, hr, hru⟩ := hcover j z
  exact (hru e ⟨he, hez⟩).trans (hru q ⟨hq, hqz⟩).symm

omit [DecidableEq I] [Fintype J] in
private theorem unitWitness_touch (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) {i : I} {s b : Bool} {u w : V} {huw : w ∈ unitEnds x u}
    (hcity : u = tip v a i s b ∨ w = tip v a i s b) :
    Touch h hn a (.inl (⟨u, ⟨w, huw⟩⟩ : UnitArc x)) (.inl i, s) := by
  let e : UnitArc x := ⟨u, ⟨w, huw⟩⟩
  rcases hcity with hcity | hcity
  · change u = tip v a i s b at hcity
    subst u
    have hs := auxSlot_square h hn a i (corner (a i) s b) w (unitArcProof e)
    rw [corner_axis] at hs
    exact Or.inl hs
  · change w = tip v a i s b at hcity
    subst w
    have hw : 1 ≤ x (tip v a i s b) u := by
      simpa only [h.feasible.symm] using unitArcProof e
    have hs := auxSlot_square h hn a i (corner (a i) s b) u hw
    rw [corner_axis] at hs
    exact Or.inr hs

omit [DecidableEq I] [Fintype J] in
private theorem unitSelected_touch (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Finset (AuxEdge v x)) {i : I} {s b : Bool}
    (hu : UnitSelected F (tip v a i s b)) :
    ∃ e, e ∈ F ∧ Touch h hn a e (.inl i, s) := by
  obtain ⟨e, he, hcity⟩ := hu
  exact ⟨.inl e, he, unitWitness_touch h hn a (huw := e.2.2) hcity⟩

omit [DecidableEq I] [Fintype J] in
private theorem rowSelected_touch (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Finset (AuxEdge v x)) {i : I} {s : Bool}
    (hr : RowSelected F i) :
    ∃ e, e ∈ F ∧ Touch h hn a e (.inl i, s) := by
  obtain ⟨b, hb⟩ := hr
  refine ⟨.inr (.inl (i, b)), hb, ?_⟩
  cases s <;> simp [Touch, auxEnds]

omit [DecidableEq I] [Fintype J] in
private theorem touch_row_cases (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (a : I → Bool) (F : Finset (AuxEdge v x)) {i : I} {s : Bool}
    {e : AuxEdge v x} (he : e ∈ F) (ht : Touch h hn a e (.inl i, s)) :
    RowSelected F i ∨ UnitSelected F (tip v a i s false) ∨
      UnitSelected F (tip v a i s true) := by
  rcases e with e | e
  · rcases e with ⟨u, ⟨w, huw⟩⟩
    let e : UnitArc x := ⟨u, ⟨w, huw⟩⟩
    rcases ht with ht | ht
    · obtain ⟨p, hcity, haxis⟩ := auxSlot_eq_square h hn a (unitArcProof e) ht
      obtain ⟨b, hp⟩ := eq_corner_of_axis p haxis
      change u = v (i, p) at hcity
      subst u
      subst p
      cases b
      · exact Or.inr (Or.inl ⟨e, he, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨e, he, Or.inl rfl⟩)
    · obtain ⟨p, hcity, haxis⟩ := auxSlot_eq_square h hn a
        (by simpa only [h.feasible.symm] using unitArcProof e) ht
      obtain ⟨b, hp⟩ := eq_corner_of_axis p haxis
      change w = v (i, p) at hcity
      subst w
      subst p
      cases b
      · exact Or.inr (Or.inl ⟨e, he, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨e, he, Or.inr rfl⟩)
  rcases e with e | e
  · rcases e with ⟨j, b⟩
    have hji : j = i := by
      rcases ht with ht | ht <;> exact Sum.inl.inj (congrArg Prod.fst ht)
    subst j
    exact Or.inl ⟨b, he⟩
  · rcases ht with ht | ht
    · exact (Sum.inr_ne_inl (congrArg (fun z : Aux v => z.1) ht)).elim
    · exact (Sum.inr_ne_inl (congrArg (fun z : Aux v => z.1) ht)).elim

omit [DecidableEq I] [Fintype J] in
theorem row_exactly_one (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (F : J → Finset (AuxEdge v x))
    (hcover : ∀ j z, ∃! e, e ∈ F j ∧ Touch h hn a e z)
    (j : J) (i : I) (s : Bool) :
    (RowSelected (F j) i ∨ UnitSelected (F j) (tip v a i s false) ∨
      UnitSelected (F j) (tip v a i s true)) ∧
    ¬(RowSelected (F j) i ∧ UnitSelected (F j) (tip v a i s false)) ∧
    ¬(RowSelected (F j) i ∧ UnitSelected (F j) (tip v a i s true)) ∧
    ¬(UnitSelected (F j) (tip v a i s false) ∧
      UnitSelected (F j) (tip v a i s true)) := by
  have hsome : RowSelected (F j) i ∨ UnitSelected (F j) (tip v a i s false) ∨
      UnitSelected (F j) (tip v a i s true) := by
    obtain ⟨e, he, _⟩ := hcover j (.inl i, s)
    exact touch_row_cases h hn a (F j) he.1 he.2
  have hrow0 : ¬(RowSelected (F j) i ∧ UnitSelected (F j) (tip v a i s false)) := by
    rintro ⟨hr, hu⟩
    obtain ⟨b, hb⟩ := hr
    obtain ⟨e, he, hcity⟩ := hu
    have hrt : Touch h hn a (.inr (.inl (i, b))) (.inl i, s) := by
      cases s <;> simp [Touch, auxEnds]
    have hut := unitWitness_touch h hn a (huw := e.2.2) hcity
    exact Sum.inr_ne_inl (selected_unique h hn a F hcover hb hrt he hut)
  have hrow1 : ¬(RowSelected (F j) i ∧ UnitSelected (F j) (tip v a i s true)) := by
    rintro ⟨hr, hu⟩
    obtain ⟨b, hb⟩ := hr
    obtain ⟨e, he, hcity⟩ := hu
    have hrt : Touch h hn a (.inr (.inl (i, b))) (.inl i, s) := by
      cases s <;> simp [Touch, auxEnds]
    have hut := unitWitness_touch h hn a (huw := e.2.2) hcity
    exact Sum.inr_ne_inl (selected_unique h hn a F hcover hb hrt he hut)
  have hunit : ¬(UnitSelected (F j) (tip v a i s false) ∧
      UnitSelected (F j) (tip v a i s true)) := by
    rintro ⟨h0, h1⟩
    obtain ⟨e0, he0, hc0⟩ := h0
    obtain ⟨e1, he1, hc1⟩ := h1
    have ht0 := unitWitness_touch h hn a (huw := e0.2.2) hc0
    have ht1 := unitWitness_touch h hn a (huw := e1.2.2) hc1
    have heq : e0 = e1 := Sum.inl.inj
      (selected_unique h hn a F hcover he0 ht0 he1 ht1)
    subst e1
    rcases hc0 with hc0 | hc0 <;> rcases hc1 with hc1 | hc1
    · exact Bool.false_ne_true (h.tip_eq.mp (hc0.symm.trans hc1)).2.2
    · have hu := unitArcProof e0
      have heq : x e0.1 e0.2.1 = 1 / 2 := by
        calc
          _ = x (tip v a i s false) (tip v a i s true) := congrArg₂ x hc0 hc1
          _ = 1 / 2 := (h.tip_halves a i s false).1
      linarith
    · have hu := unitArcProof e0
      have heq : x e0.1 e0.2.1 = 1 / 2 := by
        calc
          _ = x (tip v a i s true) (tip v a i s false) := congrArg₂ x hc1 hc0
          _ = x (tip v a i s false) (tip v a i s true) := h.feasible.symm _ _
          _ = 1 / 2 := (h.tip_halves a i s false).1
      linarith
    · exact Bool.false_ne_true (h.tip_eq.mp (hc0.symm.trans hc1)).2.2
  exact ⟨hsome, hrow0, hrow1, hunit⟩

omit [DecidableEq I] [Fintype J] in
theorem label_count (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (F : J → Finset (AuxEdge v x))
    (hcover : ∀ j z, ∃! e, e ∈ F j ∧ Touch h hn a e z)
    (j : J) (i : I) (s : Bool) :
    bit (labelM (F j) i) + bit (labelD (F j) (tip v a i s false)) +
      bit (labelD (F j) (tip v a i s true)) = 1 := by
  classical
  have hx := row_exactly_one h hn a F hcover j i s
  by_cases hr : RowSelected (F j) i <;>
    by_cases h0 : UnitSelected (F j) (tip v a i s false) <;>
    by_cases h1 : UnitSelected (F j) (tip v a i s true) <;>
    simp [labelM, labelD, bit, hr, h0, h1] at hx ⊢

#print axioms selected_unique
#print axioms label_count

end
end SquareAxes
