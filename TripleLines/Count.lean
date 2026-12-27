import TripleLines.Detection
import PartWidths

/-!
# A common value has three or more switches on three or more parts

A switch can join a region or stay out. Two such switches
would each use more than half the edges of the region.
Equality would give a partition into three shores of width four.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}

def block (l : V → I) (i : I) := univ.filter fun v => l v = i

def region (l : V → I) (S : Finset I) := univ.filter fun v => l v ∈ S

omit [DecidableEq V] [Fintype I] in
@[simp] theorem mem_block {i : I} {v : V} : v ∈ block l i ↔ l v = i := by simp [block]

omit [DecidableEq V] [Fintype I] in
@[simp] theorem mem_region {S : Finset I} {v : V} : v ∈ region l S ↔ l v ∈ S := by simp [region]

/-- No cut below three. No three shores of width four when one
has six edges in the full graph. -/
def CubicBound (g : E → V × V) (H : Finset E) : Prop :=
  (∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty → 3 ≤ (H ∩ border g U).card) ∧
  ∀ U W : Finset V, Disjoint U W → (border g W).card = 6 →
    (H ∩ border g W).card = 4 → (H ∩ border g U).card = 4 →
      (H ∩ border g (U ∪ W)).card ≠ 4

omit [Fintype V] in
private theorem union_cost (g : E → V × V) (H : Finset E) {U W : Finset V} (hd : Disjoint U W) :
    (H ∩ border g (U ∪ W)).card + 2 * (H ∩ border g U ∩ border g W).card =
      (H ∩ border g U).card + (H ∩ border g W).card := by
  simp only [border,inter_filter,inter_univ,filter_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h₁ : (g e).1 ∈ U → (g e).1 ∉ W := fun h => disjoint_left.mp hd h
  have h₂ : (g e).2 ∈ U → (g e).2 ∉ W := fun h => disjoint_left.mp hd h
  by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
    by_cases hc : (g e).1 ∈ W <;> by_cases hd' : (g e).2 ∈ W <;> simp_all

private theorem over_half (hw : CubicBound g H) {U W : Finset V}
    (hd : Disjoint U W) (hW : (border g W).card = 6) (h₄ : (H ∩ border g W).card = 4)
    (hu : (H ∩ border g U).card ≤ 4) (hu' : (H ∩ border g (U ∪ W)).card ≤ 4) :
    3 ≤ (H ∩ border g U).card →
      (H ∩ border g U).card < 2 * (H ∩ border g U ∩ border g W).card := by
  have := union_cost g H hd
  have := hw.2 U W hd hW h₄
  omega

private theorem no_two (hw : CubicBound g H) {U X Y : Finset V}
    (hne : U.Nonempty) (hx : Disjoint U X) (hy : Disjoint U Y) (hd : Disjoint X Y)
    (hX : (border g X).card = 6 ∧ (H ∩ border g X).card = 4)
    (hY : (border g Y).card = 6 ∧ (H ∩ border g Y).card = 4)
    (hu : (H ∩ border g U).card ≤ 4) (ha : (H ∩ border g (U ∪ X)).card ≤ 4)
    (hb : (H ∩ border g (U ∪ Y)).card ≤ 4) : False := by
  have h : Disjoint (H ∩ border g U ∩ border g X) (H ∩ border g U ∩ border g Y) := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    have dx : (g e).1 ∈ U → (g e).1 ∉ X := fun h => disjoint_left.mp hx h
    have dy : (g e).1 ∈ U → (g e).1 ∉ Y := fun h => disjoint_left.mp hy h
    have dX : (g e).2 ∈ U → (g e).2 ∉ X := fun h => disjoint_left.mp hx h
    have dY : (g e).2 ∈ U → (g e).2 ∉ Y := fun h => disjoint_left.mp hy h
    have hxy : (g e).1 ∈ X → (g e).1 ∉ Y := fun h => disjoint_left.mp hd h
    have hxy' : (g e).2 ∈ X → (g e).2 ∉ Y := fun h => disjoint_left.mp hd h
    have hb := mem_border.mp (mem_inter.mp (mem_inter.mp h₁).1).2
    have ha := mem_border.mp (mem_inter.mp h₁).2
    have hc := mem_border.mp (mem_inter.mp h₂).2
    by_cases hu : (g e).1 ∈ U
    · have u : (g e).2 ∈ X := by simpa [dx hu] using ha
      exact hc (iff_of_false (dy hu) (hxy' u))
    have hv : (g e).2 ∈ U := by simpa [hu] using hb
    have u : (g e).1 ∈ X := by simpa [dX hv] using ha
    exact hc (iff_of_false (hxy u) (dY hv))
  have hs := card_le_card (union_subset
    (show H ∩ border g U ∩ border g X ⊆ H ∩ border g U from inter_subset_left)
    (show H ∩ border g U ∩ border g Y ⊆ H ∩ border g U from inter_subset_left))
  rw [card_union_of_disjoint h] at hs
  have hc : Uᶜ.Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g X).card by rw [hX.1]; decide)
    have h₁ := mem_border.mp he
    have h₂ : (g e).1 ∈ X ∨ (g e).2 ∈ X := by tauto
    exact h₂.elim (fun h => ⟨_,mem_compl.mpr (disjoint_left.mp hx.symm h)⟩)
      (fun h => ⟨_,mem_compl.mpr (disjoint_left.mp hx.symm h)⟩)
  have hc' := hw.1 U hne hc
  have h₁ := over_half hw hx hX.1 hX.2 hu ha hc'
  have h₂ := over_half hw hy hY.1 hY.2 hu hb hc'
  omega

omit [Fintype I] in
private theorem positive_side (hw : CubicBound g H)
    (ht : ∀ i ∈ T, (border g (block l i)).card = 6 ∧ (H ∩ border g (block l i)).card = 4)
    (hT : T.card = 2) (hd : Disjoint R T) (hne : (region l R).Nonempty)
    (h : ∀ S ⊆ T, (H ∩ border g (region l (R ∪ S))).card ≤ 2 * T.card) : False := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hT
  have hi : i ∈ ({i,j} : Finset I) := by simp
  have hj : j ∈ ({i,j} : Finset I) := by simp
  have h₁ (t) (hh : t ∈ ({i,j} : Finset I)) : Disjoint (region l R) (block l t) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (mem_region.mp ha) (mem_block.mp hb ▸ hh)
  have h₂ : Disjoint (block l i) (block l j) :=
    disjoint_left.mpr fun _ ha hb => hij ((mem_block.mp ha).symm.trans (mem_block.mp hb))
  have h₃ (t) (hh : t ∈ ({i,j} : Finset I)) :
      (H ∩ border g (region l R ∪ block l t)).card ≤ 4 := by
    have := h {t} (singleton_subset_iff.mpr hh)
    rw [show region l (R ∪ {t}) = region l R ∪ block l t by ext; simp,hT] at this
    exact this
  have h₀ := h ∅ (empty_subset _)
  rw [union_empty,hT] at h₀
  exact no_two hw hne (h₁ i hi) (h₁ j hj) h₂ (ht i hi) (ht j hj) h₀ (h₃ i hi) (h₃ j hj)

theorem three_switches (hw : CubicBound g H)
    (hl : Function.Surjective l)
    (ht : ∀ i ∈ T, (border g (block l i)).card = 6 ∧ (H ∩ border g (block l i)).card = 4)
    (hd : Disjoint R T) (hpos : (region l (R ∪ T)).Nonempty) (hneg : (region l R)ᶜ.Nonempty)
    (h : ∀ S ⊆ T, (H ∩ border g (region l (R ∪ S))).card ≤ 2 * T.card) :
    min 3 (Fintype.card I) ≤ T.card := by
  by_contra! hbad
  have h₁ := h ∅ (empty_subset _)
  rw [union_empty] at h₁
  have h₂ := h T Subset.rfl
  by_cases hr : (region l R).Nonempty
  · by_cases hT : T.card = 2
    · exact positive_side hw ht hT hd hr h
    have := hw.1 _ hr hneg
    omega
  let D := (R ∪ T)ᶜ
  have hh : (region l D).Nonempty := by
    have he : R = ∅ := by
      ext i
      simp
      intro hi
      obtain ⟨v,hv⟩ := hl i
      exact hr ⟨v,mem_region.mpr (hv.symm ▸ hi)⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card by simp [D,he,card_compl]; omega)
    obtain ⟨v,hv⟩ := hl i
    exact ⟨v,mem_region.mpr (hv.symm ▸ hi)⟩
  by_cases hT : T.card = 2
  · apply positive_side hw ht hT (R := D) (disjoint_left.mpr fun _ hh' ht' =>
      mem_compl.mp hh' (mem_union_right _ ht')) hh
    intro S hs
    rw [show border g (region l (D ∪ S)) = border g (region l (R ∪ (T \ S))) by
      ext e
      have aux (v) (hv : l v ∈ S) := hs hv
      have ds (v) (hv : l v ∈ R) := disjoint_left.mp hd hv
      have eq (v) : v ∈ region l (D ∪ S) ↔ v ∉ region l (R ∪ (T \ S)) := by
        simp only [mem_region,D,mem_union,mem_compl,mem_sdiff]
        specialize aux v
        specialize ds v
        tauto
      simp only [mem_border,eq,not_iff_not]]
    exact h _ sdiff_subset
  have hr' : (region l (R ∪ T))ᶜ.Nonempty := by
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,mem_compl.mpr fun h => mem_compl.mp (mem_region.mp hv) (mem_region.mp h)⟩
  have := hw.1 _ hpos hr'
  omega

#print axioms three_switches

end
end RailBridge.PairRank
