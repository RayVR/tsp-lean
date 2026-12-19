import SquareUnitDegree

/-!
# Vertices of the square matching graph

Each square row gives one vertex. Each other city gives two vertices.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

def unitEnds (x : V → V → ℝ) (u : V) : Finset V :=
  univ.filter fun w => 1 ≤ x u w

def UnitEnd (x : V → V → ℝ) (u : V) := {w : V // w ∈ unitEnds x u}

noncomputable instance unitEndFintype (x : V → V → ℝ) (u : V) :
    Fintype (UnitEnd x u) :=
  Fintype.ofFinset (unitEnds x u) (by intro w; rfl)

def Outside (v : I × Bool × Bool → V) := {u : V // u ∉ Set.range v}

noncomputable instance outsideFintype (v : I × Bool × Bool → V) :
    Fintype (Outside v) :=
  Fintype.ofFinset (univ.filter fun u => u ∉ Set.range v) (by
    intro u
    simp only [mem_filter, mem_univ, true_and]
    rfl)

instance outsideDecidableEq (v : I × Bool × Bool → V) : DecidableEq (Outside v) := by
  unfold Outside
  infer_instance

abbrev AuxBase (v : I × Bool × Bool → V) := I ⊕ Outside v

abbrev Aux (v : I × Bool × Bool → V) := AuxBase v × Bool

omit [DecidableEq I] in
def cityEquiv (h : Point v x) : (I × Bool × Bool) ⊕ Outside v ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective v h.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl fun u => u ∈ Set.range v)

omit [DecidableEq I] in
private theorem unitEnd_card (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (u : V) (hu : u ∉ Set.range v) : Fintype.card (UnitEnd x u) = 2 := by
  rw [show Fintype.card (UnitEnd x u) = (unitEnds x u).card from
    Fintype.card_coe (unitEnds x u)]
  simpa only [unitEnds] using (h.unit_degree hn u).trans (if_neg hu)

omit [DecidableEq I] in
def outsideEquiv (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (u : Outside v) : UnitEnd x u.1 ≃ Bool := by
  exact Fintype.equivOfCardEq (by rw [unitEnd_card h hn u.1 u.2, Fintype.card_bool])

def squareIndex (v : I × Bool × Bool → V) (u : V) (hu : u ∈ Set.range v) :
    I × Bool × Bool := Classical.choose hu

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem squareIndex_spec (v : I × Bool × Bool → V) (u : V) (hu : u ∈ Set.range v) :
    v (squareIndex v u hu) = u := Classical.choose_spec hu

omit [DecidableEq I] in
theorem sum_cities (h : Point v x) (F : V → ℕ) :
    (∑ u, F u) = (∑ p : I × Bool × Bool, F (v p)) + ∑ u : Outside v, F u.1 := by
  rw [← Equiv.sum_comp (cityEquiv h) F, Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] in
theorem unitEnd_card_all (h : Point v x) (hn : 3 ≤ Fintype.card V) (u : V) :
    Fintype.card (UnitEnd x u) = if u ∈ Set.range v then 1 else 2 := by
  rw [show Fintype.card (UnitEnd x u) = (unitEnds x u).card from
    Fintype.card_coe (unitEnds x u)]
  exact h.unit_degree hn u

omit [DecidableEq I] in
def auxSlot (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (u w : V) (hw : 1 ≤ x u w) : Aux v :=
  if hu : u ∈ Set.range v then
    (.inl (squareIndex v u hu).1,
      axis (a (squareIndex v u hu).1) (squareIndex v u hu).2)
  else
    (.inr ⟨u, hu⟩, outsideEquiv h hn ⟨u, hu⟩ ⟨w, by simp [unitEnds, hw]⟩)

omit [DecidableEq I] in
theorem auxSlot_square (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (i : I) (p : Bool × Bool) (w : V) (hw : 1 ≤ x (v (i, p)) w) :
    auxSlot h hn a (v (i, p)) w hw = (.inl i, axis (a i) p) := by
  rw [auxSlot, dif_pos (Set.mem_range_self (i, p))]
  have he := h.injective (squareIndex_spec v (v (i, p)) (Set.mem_range_self (i, p)))
  rw [he]

omit [DecidableEq I] in
theorem auxSlot_outside (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (u : Outside v) (w : V) (hw : 1 ≤ x u.1 w) :
    auxSlot h hn a u.1 w hw =
      (.inr u, outsideEquiv h hn u ⟨w, by simp [unitEnds, hw]⟩) := by
  rw [auxSlot, dif_neg u.2]
  congr 2

omit [DecidableEq I] in
theorem auxSlot_eq_square (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) {i : I} {s : Bool}
    (he : auxSlot h hn a u w hw = (.inl i, s)) :
    ∃ p : Bool × Bool, u = v (i, p) ∧ axis (a i) p = s := by
  classical
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨j, p⟩, rfl⟩ := hu
    rw [auxSlot_square] at he
    have hji : j = i := Sum.inl.inj (congrArg Prod.fst he)
    subst j
    exact ⟨p, rfl, congrArg Prod.snd he⟩
  rw [auxSlot_outside h hn a ⟨u, hu⟩] at he
  exact (Sum.inr_ne_inl (congrArg Prod.fst he)).elim

omit [DecidableEq I] in
theorem auxSlot_eq_outside (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) (z : Outside v) {s : Bool}
    (he : auxSlot h hn a u w hw = (.inr z, s)) : u = z.1 := by
  classical
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨j, p⟩, rfl⟩ := hu
    rw [auxSlot_square] at he
    exact (Sum.inl_ne_inr (congrArg Prod.fst he)).elim
  rw [auxSlot_outside h hn a ⟨u, hu⟩] at he
  exact congrArg (fun y : Aux v => match y.1 with
    | .inl _ => u
    | .inr r => r.1) he

omit [Fintype I] [DecidableEq I] in
theorem unit_ne (h : Point v x) {u w : V} (hw : 1 ≤ x u w) : u ≠ w := by
  intro huw
  subst w
  rw [h.feasible.diag_zero] at hw
  norm_num at hw

omit [DecidableEq I] in
theorem unitSlot_ne (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) :
    auxSlot h hn a u w hw ≠
      auxSlot h hn a w u (by simpa only [h.feasible.symm] using hw) := by
  classical
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨i, p⟩, rfl⟩ := hu
    by_cases hwv : w ∈ Set.range v
    · obtain ⟨⟨j, q⟩, rfl⟩ := hwv
      rw [auxSlot_square, auxSlot_square]
      intro he
      have hij : i = j := Sum.inl.inj (congrArg Prod.fst he)
      subst j
      have haxis : axis (a i) p = axis (a i) q := congrArg Prod.snd he
      have hpq : p = q ∨ q = next p ∨ p = next q := by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases ha : a i <;> cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
          simp [axis, next] at haxis ⊢
      rcases hpq with rfl | hpq | hpq
      · exact unit_ne h hw rfl
      · subst q
        rw [h.half] at hw
        norm_num at hw
      · subst p
        rw [h.feasible.symm, h.half] at hw
        norm_num at hw
    · rw [auxSlot_square, auxSlot_outside h hn a ⟨w, hwv⟩]
      intro he
      exact Sum.inl_ne_inr (congrArg Prod.fst he)
  · by_cases hwv : w ∈ Set.range v
    · obtain ⟨⟨j, q⟩, rfl⟩ := hwv
      rw [auxSlot_outside h hn a ⟨u, hu⟩, auxSlot_square]
      intro he
      exact Sum.inr_ne_inl (congrArg Prod.fst he)
    · rw [auxSlot_outside h hn a ⟨u, hu⟩, auxSlot_outside h hn a ⟨w, hwv⟩]
      intro he
      have huw : u = w := congrArg (fun z : Aux v => match z.1 with
        | .inl _ => u
        | .inr z => z.1) he
      exact unit_ne h hw huw

#print axioms outsideEquiv
#print axioms cityEquiv
#print axioms sum_cities
#print axioms auxSlot_square
#print axioms auxSlot_outside
#print axioms auxSlot_eq_square
#print axioms auxSlot_eq_outside
#print axioms unitSlot_ne

end
end SquareAxes
