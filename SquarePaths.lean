import SquareLabelLaw

/-!
# The two labels of a unit edge

At a city on two unit edges, the two auxiliary vertices select
an internal edge together or each selects its incident unit edge.
Thus the bit for a second copy agrees along each unit path.
-/

namespace SquareAxes

open Finset FractionalCuts
open scoped Classical

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)

private theorem outside_slot_inj (u : Rest v t) (w : UnitEnd x u.1) (e : UnitArc x)
    (he : (auxEnds h hn a (.inl e)).1 = .inl (.inr u,outsideEquiv h hn u w)) :
    e = ⟨u.1,w⟩ := by
  rcases e with ⟨r,y⟩
  have hx : r = u.1 := auxSlot_eq_outside h hn a (unitArcProof ⟨r,y⟩) u he
  subst r
  change auxSlot h hn a u.1 y.1 (unitArcProof ⟨u.1,y⟩) = _ at he
  rw [auxSlot_outside h hn a u] at he
  have hy : y = w := (outsideEquiv h hn u).injective (congrArg Prod.snd (Sum.inl.inj he))
  rw [hy]

variable {J : Type} (F : J → Finset (AuxEdge v t x))
    (hc : ∀ j z, ∃! e, e ∈ F j ∧ Touch h hn a e z)

include hc

private theorem internal_excludes (j : J) (u : Rest v t) (n : Fin 4)
    (ht : Sum.inr (Sum.inr (u,n)) ∈ F j) : ¬ UnitSelected (F j) u.1 := by
  rintro ⟨e,he,hd⟩
  have hu : ∃ b, Touch h hn a (.inl e) (.inl (.inr u,b)) := by
    rcases hd with hd | hd
    · have hs : 1 ≤ x u.1 e.2.1 := hd ▸ unitArcProof e
      have heq : (auxEnds h hn a (.inl e)).1 = auxSlot h hn a u.1 e.2.1 hs := by
        change auxSlot h hn a e.1 e.2.1 (unitArcProof e) = _
        congr 1
      rw [auxSlot_outside h hn a u] at heq
      exact ⟨_,Or.inl heq⟩
    have hs : 1 ≤ x u.1 e.1 := by rw [h.feasible.symm,←hd]; exact unitArcProof e
    have heq : (auxEnds h hn a (.inl e)).2 = auxSlot h hn a u.1 e.1 hs := by
      change auxSlot h hn a e.2.1 e.1 (unitArcProof (reverseUnitArc h e)) = _
      congr 1
    rw [auxSlot_outside h hn a u] at heq
    exact ⟨_,Or.inr heq⟩
  obtain ⟨b,hb⟩ := hu
  have ha : Touch h hn a (.inr (.inr (u,n))) (.inl (.inr u,b)) := by
    cases b <;> simp [Touch,auxEnds]
  exact Sum.inl_ne_inr (selected_unique h hn a F hc he hb ht ha)

private theorem outside_select (j : J) (u : Rest v t) (w : UnitEnd x u.1)
    (hu : UnitSelected (F j) u.1) :
    Sum.inl (⟨u.1,w⟩ : UnitArc x) ∈ F j ∨ Sum.inl (reverseUnitArc h ⟨u.1,w⟩) ∈ F j := by
  obtain ⟨e,⟨he,ht⟩,_⟩ := hc j (.inl (.inr u,outsideEquiv h hn u w))
  rcases e with e | (⟨i,b⟩ | ⟨p,n⟩)
  · rcases ht with ht | ht
    · rw [outside_slot_inj h hn a u w e ht] at he
      exact .inl he
    have hx := outside_slot_inj h hn a u w (reverseUnitArc h e) ht
    exact Or.inr (by rw [← hx]; exact he)
  · rcases ht with ht | ht <;> exact (Sum.inl_ne_inr (congrArg Prod.fst (Sum.inl.inj ht))).elim
  have hp : p = u := by
    rcases ht with ht | ht <;> exact Sum.inr.inj (congrArg Prod.fst (Sum.inl.inj ht))
  subst p
  exact (internal_excludes h hn a F hc j u n he hu).elim

private theorem selected_arc (j : J) (e : UnitArc x) :
    UnitSelected (F j) e.1 ↔
      Sum.inl e ∈ F j ∨ Sum.inl (reverseUnitArc h e) ∈ F j := by
  constructor
  · intro hu
    by_cases hs : e.1 ∈ Set.range v ∨ e.1 ∈ Set.range t
    · have huq : ∀ r : UnitArc x, r.1 = e.1 → r = e := by
        rcases e with ⟨u,w⟩
        have hcard : Fintype.card (UnitEnd x u) = 1 := (unitEnd_card_all h hn u).trans (if_pos hs)
        have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        rintro ⟨p,z⟩ hpu
        change p = u at hpu
        subst p
        rw [@Subsingleton.elim _ hsub z w]
      obtain ⟨r,hr,hc | hc⟩ := hu
      · exact .inl ((huq r hc) ▸ hr)
      · have he := huq (reverseUnitArc h r) hc
        exact .inr (by rw [← he]; exact hr)
    exact outside_select h hn a F hc j ⟨e.1,hs⟩ e.2 hu
  rintro (he | he)
  · exact ⟨e,he,Or.inl rfl⟩
  exact ⟨reverseUnitArc h e,he,Or.inr rfl⟩

theorem label_unit (j : J) (u w : V) (hu : 1 ≤ x u w) :
    labelD (F j) u = labelD (F j) w := by
  let e : UnitArc x := ⟨u,⟨w,by simp [unitEnds,hu]⟩⟩
  unfold labelD
  apply decide_eq_decide.mpr
  change UnitSelected (F j) e.1 ↔ UnitSelected (F j) (reverseUnitArc h e).1
  rw [selected_arc h hn a F hc,selected_arc h hn a F hc]
  exact or_comm

theorem label_freq [Fintype J] [DecidableEq I]
    (he : ∀ e, 6 * (univ.filter fun j => e ∈ F j).card = Fintype.card J) (u : V) :
    3 * (∑ j, bit (labelD (F j) u)) = Fintype.card J := by
  have hnw : 0 < Fintype.card (UnitEnd x u) := by
    rw [unitEnd_card_all h hn]
    split <;> decide
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hnw
  let e : UnitArc x := ⟨u,w⟩
  let r := reverseUnitArc h e
  have hd (j : J) : ¬(Sum.inl e ∈ F j ∧ Sum.inl r ∈ F j) := by
    rintro ⟨h1,h2⟩
    have heq := selected_unique h hn a F hc (z := (auxEnds h hn a (.inl e)).1)
      h1 (.inl rfl) h2 (.inr rfl)
    exact unit_ne h (unitArcProof e) (congrArg Sigma.fst (Sum.inl.inj heq))
  have hi (j : J) : bit (labelD (F j) u) = (if Sum.inl e ∈ F j then 1 else 0) +
      (if Sum.inl r ∈ F j then 1 else 0) := by
    have ha : UnitSelected (F j) u ↔ Sum.inl e ∈ F j ∨ Sum.inl r ∈ F j :=
      selected_arc h hn a F hc j e
    simp only [bit,labelD,decide_eq_true_eq,ha]
    have hh := hd j
    split_ifs <;> first | rfl | tauto
  simp_rw [hi]
  rw [sum_add_distrib,← card_filter,← card_filter]
  have h1 := he (.inl e)
  have h2 := he (.inl r)
  omega

#print axioms label_unit
#print axioms label_freq

end
end SquareAxes
