import MixedCities

/-!
# Vertices of the matching graph

Each square row and each triangle gives one vertex. Each other city gives two vertices.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

abbrev Aux (v : I × Bool × Bool → V) (t : T × Fin 3 → V) :=
  ((I ⊕ Rest v t) × Bool) ⊕ T

def outsideEquiv (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (u : Rest v t) : UnitEnd x u.1 ≃ Bool := by
  exact Fintype.equivOfCardEq (by rw [h.rest_deg hn u, Fintype.card_bool])

theorem unitEnd_card_all (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (u : V) :
    Fintype.card (UnitEnd x u) = if u ∈ Set.range v ∨ u ∈ Set.range t then 1 else 2 := by
  rw [show Fintype.card (UnitEnd x u) = (unitEnds x u).card from
    Fintype.card_coe (unitEnds x u)]
  exact h.unit_degree hn u

def auxSlot (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (u w : V) (hw : 1 ≤ x u w) : Aux v t :=
  if hu : u ∈ Set.range v then
    let p := Classical.choose hu
    .inl (.inl p.1, axis (a p.1) p.2)
  else if ht : u ∈ Set.range t then
    .inr (Classical.choose ht).1
  else
    let y : Rest v t := ⟨u,not_or_intro hu ht⟩
    .inl (.inr y, outsideEquiv h hn y ⟨w, by simp [y,unitEnds,hw]⟩)

theorem auxSlot_square (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (i : I) (p : Bool × Bool) (w : V) (hw : 1 ≤ x (v (i, p)) w) :
    auxSlot h hn a (v (i, p)) w hw = .inl (.inl i, axis (a i) p) := by
  have hu : v (i,p) ∈ Set.range v := Set.mem_range_self (i,p)
  rw [auxSlot, dif_pos hu, h.injective (Classical.choose_spec hu)]

theorem auxSlot_triangle (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (j : T) (p : Fin 3) (w : V) (hw : 1 ≤ x (t (j, p)) w) :
    auxSlot h hn a (t (j, p)) w hw = .inr j := by
  have hu : t (j,p) ∉ Set.range v := by
    rintro ⟨q,hq⟩
    exact h.apart q (j,p) hq
  have ht : t (j,p) ∈ Set.range t := Set.mem_range_self (j,p)
  rw [auxSlot, dif_neg hu, dif_pos ht, h.unique (Classical.choose_spec ht)]

theorem auxSlot_outside (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    (u : Rest v t) (w : V) (hw : 1 ≤ x u.1 w) :
    auxSlot h hn a u.1 w hw =
      .inl (.inr u, outsideEquiv h hn u ⟨w, by simp [unitEnds, hw]⟩) := by
  rw [auxSlot, dif_neg (not_or.mp u.2).1, dif_neg (not_or.mp u.2).2]

theorem auxSlot_eq_square (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) {i : I} {s : Bool}
    (he : auxSlot h hn a u w hw = .inl (.inl i, s)) :
    ∃ p : Bool × Bool, u = v (i, p) ∧ axis (a i) p = s := by
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨j, p⟩, rfl⟩ := hu
    rw [auxSlot_square] at he
    have hji : j = i := Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj he))
    subst j
    exact ⟨p, rfl, congrArg Prod.snd (Sum.inl.inj he)⟩
  rw [auxSlot, dif_neg hu] at he
  split at he <;> simp at he

theorem auxSlot_eq_triangle (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) {j : T} (he : auxSlot h hn a u w hw = .inr j) :
    ∃ p : Fin 3, u = t (j,p) := by
  by_cases ht : u ∈ Set.range t
  · obtain ⟨⟨k, p⟩, rfl⟩ := ht
    rw [auxSlot_triangle] at he
    obtain rfl := Sum.inr.inj he
    exact ⟨p,rfl⟩
  simp [auxSlot,ht] at he
  split at he <;> contradiction

theorem auxSlot_eq_outside (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) (z : Rest v t) {s : Bool}
    (he : auxSlot h hn a u w hw = .inl (.inr z, s)) : u = z.1 := by
  by_cases hu : u ∈ Set.range v ∨ u ∈ Set.range t
  · rcases hu with ⟨⟨i, p⟩, rfl⟩ | ⟨⟨j, p⟩, rfl⟩
    · rw [auxSlot_square] at he
      simp at he
    rw [auxSlot_triangle] at he
    contradiction
  rw [auxSlot_outside h hn a ⟨u, hu⟩] at he
  exact congrArg Subtype.val (Sum.inr.inj (congrArg Prod.fst (Sum.inl.inj he)))

omit [Fintype I] [Fintype T] in
theorem unit_ne (h : Mixed v t x) {u w : V} (hw : 1 ≤ x u w) : u ≠ w := by
  intro huw
  subst w
  rw [h.feasible.diag_zero] at hw
  norm_num at hw

theorem unitSlot_ne (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)
    {u w : V} (hw : 1 ≤ x u w) :
    auxSlot h hn a u w hw ≠
      auxSlot h hn a w u (by simpa only [h.feasible.symm] using hw) := by
  intro he
  rcases hs : auxSlot h hn a u w hw with ⟨i | z,s⟩ | j
  · obtain ⟨p,rfl,hp⟩ := auxSlot_eq_square h hn a hw hs
    obtain ⟨q,rfl,hq⟩ := auxSlot_eq_square h hn a _ (he.symm.trans hs)
    have haxis := hp.trans hq.symm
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
  · have hu := auxSlot_eq_outside h hn a hw z hs
    have hw' := auxSlot_eq_outside h hn a _ z (he.symm.trans hs)
    exact unit_ne h hw (hu.trans hw'.symm)
  · obtain ⟨p,rfl⟩ := auxSlot_eq_triangle h hn a hw hs
    obtain ⟨q,rfl⟩ := auxSlot_eq_triangle h hn a _ (he.symm.trans hs)
    have hpq : p ≠ q := fun e => unit_ne h hw (by rw [e])
    rw [h.tri j p q hpq] at hw
    norm_num at hw

#print axioms outsideEquiv
#print axioms auxSlot_square
#print axioms auxSlot_triangle
#print axioms auxSlot_outside
#print axioms auxSlot_eq_square
#print axioms auxSlot_eq_triangle
#print axioms auxSlot_eq_outside
#print axioms unitSlot_ne

end
end SquareAxes
