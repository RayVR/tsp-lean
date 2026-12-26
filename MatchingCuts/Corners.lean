import NestedCutTours

/-!
# Ten-edge cuts with distinct endpoints

In a quartic bipartite graph with the size bounds, two matching
boundaries give each nonempty corner internal degree at least two.
Thus all four corners of a crossing pair meet the cut bound of ten.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

/-- Five vertices exclude the four-vertex trees with boundary ten. -/
def Major (g : E → V × V) (X : Finset V) :=
  5 ≤ X.card ∧ 5 ≤ Xᶜ.card ∧ (border g X).card = 10

/-- The ten edges have twenty distinct endpoints. -/
def MatchingCuts (g : E → V × V) :=
  ∀ X, Major g X → ∀ v, (border g X ∩ star g v).card ≤ 1

omit [DecidableEq E] in
theorem border_complement (g : E → V × V) (X : Finset V) :
    border g Xᶜ = border g X := by
  ext e
  simp
  tauto

omit [DecidableEq E] in
theorem Major.other (h : Major g X) : Major g Xᶜ :=
  ⟨h.2.1,by rw [compl_compl]; exact h.1,by rw [border_complement]; exact h.2.2⟩

omit [DecidableEq E] in
theorem Large.major (h : Large g X) : Major g X :=
  ⟨(by decide : 5 ≤ 8).trans h.1,(by decide : 5 ≤ 8).trans h.2.1,h.2.2⟩

omit [Fintype E] [DecidableEq E] in
theorem other_subset (h : X ⊆ C) : Cᶜ ⊆ Xᶜ :=
  fun _ hv => mem_compl.mpr fun ha => mem_compl.mp hv (h ha)

private theorem ten_ends (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : MatchingCuts g)
    (hx : Major g X) : 10 ≤ X.card := by
  have hsum := CycleMidpoint.shore_degrees hl (border g X) X
  rw [inter_self,hx.2.2] at hsum
  have h := sum_le_sum (s := X) (fun v _ => hm X hx v)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  omega

theorem Major.large (hx : Major g X) (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : MatchingCuts g) :
    Large g X := by
  have := ten_ends hl hm hx
  have := ten_ends hl hm hx.other
  exact ⟨by omega,by omega,hx.2.2⟩

omit [Fintype V] in
theorem border_meet (g : E → V × V) (A B : Finset V) :
    border g (A ∩ B) ⊆ border g A ∪ border g B := by
  intro e he
  simp only [mem_border,mem_inter,mem_union] at *
  tauto

theorem corner_size (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g)
    (ha : Major g A) (hb : Major g B) (hne : (A ∩ B).Nonempty) :
    5 ≤ (A ∩ B).card := by
  let U := A ∩ B
  have hp (v) (_ : v ∈ U) : (border g U ∩ star g v).card ≤ 2 := by
    have hsub : border g U ∩ star g v ⊆ (border g A ∩ star g v) ∪ (border g B ∩ star g v) := by
      rw [← union_inter_distrib_right]
      exact inter_subset_inter (border_meet g A B) Subset.rfl
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hm _ ha v) (hm _ hb v)))
  have hsum := CycleMidpoint.shore_degrees hl (border g U) U
  rw [inter_self] at hsum
  have h := sum_le_sum hp
  rw [sum_const,smul_eq_mul] at h
  have he : 5 ≤ Uᶜ.card := ha.2.1.trans (card_le_card (other_subset inter_subset_left))
  change 5 ≤ U.card
  by_contra! hu
  have hpos : 0 < U.card := card_pos.mpr hne
  have hbnd := hw (fun v => decide (v ∈ U)) U.card hpos (by omega) (by
    rintro (_|_)
    · simpa [side,show univ.filter (fun v => v ∉ U) = Uᶜ from by ext; simp] using
        (show U.card ≤ Uᶜ.card by omega)
    simp [side,filter_mem_eq_inter])
  rw [← card_border_boundary] at hbnd
  omega

theorem gap_size (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) (hx : Major g X) (hn : ¬ C ⊆ X) : 5 ≤ (C \ X).card := by
  rw [sdiff_eq_inter_compl]
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  exact corner_size hl hw hm hc hx.other ⟨v,mem_inter.mpr ⟨hv,mem_compl.mpr hv'⟩⟩

theorem common_le (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) (hx : Major g X) (hs : X ⊂ C) :
    (border g X ∩ border g C).card ≤ 5 := by
  have hd := gap_size hl hw hm hc hx hs.2
  have ho : 5 ≤ (C \ X)ᶜ.card :=
    hc.2.1.trans (card_le_card (other_subset sdiff_subset))
  have := ten_lower hw (A := C \ X) (by omega) (by omega)
  have h := border_difference g hs.1
  rw [hc.2.2,hx.2.2,inter_comm] at h
  omega

#print axioms common_le

end
end RailBridge.Paired.Ten
