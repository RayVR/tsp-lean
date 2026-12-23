import Prescribed.Rates
import Prescribed.Ends

/-!
# Repairs at four contacts

At most two contacts can miss a group of two edges.
Each such group needs a repair in one sixth of the rows.
One copy of the search link in the repair set gives two copies in the walk.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {U : Finset V} {D : Finset E}
    {L : Finset (SearchGroup V E)} {q : ℕ} {X : Fin (3 * q) → Finset E}

/-- The two other contacts require at most q extra repairs across all 3q rows. -/
theorem SearchGroups.four_terminal_repair (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hu : insert y U = (univ.erase r).erase x)
    (hf : ∀ b ∈ L, b.center = y →
      b.edges = star g y \ (star g r ∪ star g x))
    (hd : LowEdges L D) (hdx : star g x \ star g r ⊆ D)
    (hr : ∀ i, Disjoint (X i) (star g r))
    (hb : ∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) =
      q * (if e ∈ D then 1 else 2))
    (ho : ∀ i v, Odd (X i ∩ star g v).card ↔ Touch g r v) :
    ∃ R : Fin (3 * q) → Finset E,
      (∀ i, Disjoint (R i) (star g r)) ∧
      (∑ i, (R i).card) ≤ q ∧
      ∀ i c, c ∈ L → Touch g r c.center → 2 ≤ c.edges.card →
        ((X i ∪ R i) ∩ c.edges).Nonempty := by
  classical
  let C := L.filter fun c ↦
    Touch g r c.center ∧ c.center ≠ y ∧ 2 ≤ c.edges.card
  let R : Fin (3 * q) → Finset E := fun i ↦
    (C.filter fun c ↦ ¬ (X i ∩ c.edges).Nonempty).image SearchGroup.link
  have hcenter (c : SearchGroup V E) (hc : c ∈ C) : c.center ∈ U := by
    have hcL := (mem_filter.mp hc).1
    have hcy := (mem_filter.mp hc).2.2.1
    have hce := (h.without_two hl hu hcL).1
    exact (mem_insert.mp hce).resolve_left hcy
  have hCcard : C.card ≤ 2 := by
    have hinj : Set.InjOn SearchGroup.center (C : Set (SearchGroup V E)) := by
      intro a ha b hb hab
      have haC : a ∈ C := ha
      have hbC : b ∈ C := hb
      exact h.common_center hg (Or.inl (hcenter a haC))
        (mem_filter.mp haC).1 (mem_filter.mp hbC).1 hab
        (mem_filter.mp haC).2.2.2 (mem_filter.mp hbC).2.2.2
    have himage : C.card = (C.image SearchGroup.center).card :=
      (card_image_iff.mpr hinj).symm
    let T := (univ.filter (Touch g r)) \ {x, y}
    have hsub : C.image SearchGroup.center ⊆ T := by
      intro v hv
      obtain ⟨c, hcC, rfl⟩ := mem_image.mp hv
      have hcL := (mem_filter.mp hcC).1
      have hct := (mem_filter.mp hcC).2.1
      have hcy := (mem_filter.mp hcC).2.2.1
      have hcx := (h.without_two hl hu hcL).2.2.1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hct⟩, by simp [hcx, hcy]⟩
    have hpair : ({x, y} : Finset V) ⊆ univ.filter (Touch g r) := by
      intro v hv
      rcases mem_insert.mp hv with hvx | hvy
      · exact mem_filter.mpr ⟨mem_univ _, hvx ▸ hx⟩
      · exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp hvy ▸ hy⟩
    have hTcard : T.card = 2 := by
      rw [card_sdiff hpair, contacts_card hg hl h6 hn r, card_pair hxy]
    rw [himage]
    exact (card_le_card hsub).trans_eq hTcard
  have bad_count (c : SearchGroup V E) (hc : c ∈ C) :
      2 * (univ.filter fun i ↦ ¬ (X i ∩ c.edges).Nonempty).card = q := by
    have hcL := (mem_filter.mp hc).1
    have hct := (mem_filter.mp hc).2.1
    have hcy := (mem_filter.mp hc).2.2.1
    have hc2 := (mem_filter.mp hc).2.2.2
    obtain ⟨_, _, _, hsub⟩ := h.without_two hl hu hcL
    have hres : c.edges ⊆ star g c.center \ star g r := by
      intro e he
      have he' := hsub he
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp he').1,
        fun her ↦ (mem_sdiff.mp he').2 (mem_union_left _ her)⟩
    have hc3 : c.edges.card ≤ 3 := by
      calc
        _ ≤ (star g c.center \ star g r).card := card_le_card hres
        _ = 3 := hct.residual_three hg h6 hn
    have hcCard : c.edges.card = 2 := by
      apply Nat.le_antisymm ?_ hc2
      apply Classical.byContradiction
      intro hn2
      have hcEq : c.edges.card = 3 := by omega
      have heqFull : c.edges = star g c.center \ star g r :=
        eq_of_subset_of_card_le hres (by rw [hct.residual_three hg h6 hn, hcEq])
      obtain ⟨b, hbL, hlink⟩ := h.parent_outside hcL (hcenter c hc)
      have hbLink := (h.without_two hl hu hbL).2.2.2 (h.incident b hbL).1
      have hlinkRes : b.link ∈ star g c.center \ star g r :=
        mem_sdiff.mpr ⟨(mem_sdiff.mp hlink).1,
          fun her ↦ (mem_sdiff.mp hbLink).2 (mem_union_left _ her)⟩
      exact (mem_sdiff.mp hlink).2 (heqFull.symm ▸ hlinkRes)
    obtain ⟨e, hec, heq, hde⟩ :=
      h.contact_single hg hl h6 hn hu hf hd hdx hcL hct hcCard
    have heY : e ∈ star g c.center \ star g r := by rw [heq]; simp
    have her : e ∉ star g r := (mem_sdiff.mp heY).2
    have heD : e ∉ D := fun heD ↦ hcy (hde.mp heD)
    have hcD0 : (D ∩ c.edges).card = 0 := by
      have hcD := (hd c hcL).2
      rw [hcCard, if_neg (by decide)] at hcD
      exact hcD
    have hedge (a : E) (ha : a ∈ c.edges) :
        (∑ i, if a ∈ X i then 1 else 0) = q * 2 := by
      have har : a ∉ star g r := (mem_sdiff.mp (hres ha)).2
      have haD : a ∉ D := by
        intro haD
        have hempty := card_eq_zero.mp hcD0
        exact not_mem_empty a (hempty ▸ mem_inter.mpr ⟨haD, ha⟩)
      rw [hb a har, if_neg haD]
    have hsumC : (∑ i, (X i ∩ c.edges).card) = q * 4 := by
      rw [sum_inter_counts]
      calc
        (∑ a ∈ c.edges, ∑ i, if a ∈ X i then 1 else 0) =
            ∑ _a ∈ c.edges, q * 2 := sum_congr rfl fun a ha ↦ hedge a ha
        _ = q * 4 := by simp [hcCard]; omega
    have hsumE : (∑ i, if e ∈ X i then 1 else 0) = q * 2 := by
      rw [hb e her, if_neg heD]
    let Y := star g c.center \ star g r
    have hrg (i) : X i ∩ star g c.center = X i ∩ Y := by
      rw [← inter_sdiff_assoc]
      exact (sdiff_eq_self_of_disjoint ((hr i).mono_left inter_subset_left)).symm
    have hrowCard (i) :
        (X i ∩ Y).card = (X i ∩ c.edges).card + (if e ∈ X i then 1 else 0) := by
      change (X i ∩ (star g c.center \ star g r)).card = _
      rw [heq]
      by_cases hi : e ∈ X i
      · rw [if_pos hi, show X i ∩ insert e c.edges = insert e (X i ∩ c.edges) by
          ext a; by_cases ha : a = e <;> simp [ha, hi], card_insert_of_not_mem (by simp [hec])]
      rw [if_neg hi, add_zero, show X i ∩ insert e c.edges = X i ∩ c.edges by
        ext a; by_cases ha : a = e <;> simp [ha, hi]]
    have hrow (i : Fin (3 * q)) :
        2 * (if ¬ (X i ∩ c.edges).Nonempty then 1 else 0) +
          (X i ∩ c.edges).card = (if e ∈ X i then 1 else 0) + 1 := by
      have hodd : Odd ((X i ∩ c.edges).card + (if e ∈ X i then 1 else 0)) := by
        rw [← hrowCard]
        rw [← hrg]
        exact (ho i c.center).mpr hct
      have hle : (X i ∩ c.edges).card ≤ 2 :=
        (card_le_card inter_subset_right).trans_eq hcCard
      by_cases hm : ¬ (X i ∩ c.edges).Nonempty
      · have hz : (X i ∩ c.edges).card = 0 :=
          card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hm)
        by_cases hi : e ∈ X i
        · simp [hm, hz, hi]
        · simp [hz, hi] at hodd
      · have hp : 0 < (X i ∩ c.edges).card := card_pos.mpr (not_not.mp hm)
        obtain ⟨k, hk⟩ := hodd
        by_cases hi : e ∈ X i
        · simp [hi] at hk
          simp [hm, hi]
          omega
        · simp [hi] at hk
          simp [hm, hi]
          omega
    let N := univ.filter fun i ↦ ¬ (X i ∩ c.edges).Nonempty
    have hN : N.card = ∑ i, if ¬ (X i ∩ c.edges).Nonempty then 1 else 0 := by
      change (univ.filter fun i ↦ ¬ (X i ∩ c.edges).Nonempty).card =
        ∑ i ∈ univ, if ¬ (X i ∩ c.edges).Nonempty then 1 else 0
      rw [card_eq_sum_ones, sum_filter]
    have htotal : 2 * N.card + ∑ i, (X i ∩ c.edges).card =
        (∑ i, if e ∈ X i then 1 else 0) + 3 * q := by
      calc
        _ = ∑ i, (2 * (if ¬ (X i ∩ c.edges).Nonempty then 1 else 0) +
            (X i ∩ c.edges).card) := by rw [hN, mul_sum, sum_add_distrib]
        _ = ∑ i, ((if e ∈ X i then 1 else 0) + 1) := sum_congr rfl fun i _ ↦ hrow i
        _ = _ := by rw [sum_add_distrib]; simp
    change 2 * N.card = q
    omega
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i
    rw [disjoint_left]
    intro e heR her
    obtain ⟨c, hc, rfl⟩ := mem_image.mp heR
    have hcC := (mem_filter.mp hc).1
    have hcL := (mem_filter.mp hcC).1
    have hlink := (h.incident c hcL).1
    have havoid := (h.without_two hl hu hcL).2.2.2 hlink
    exact (mem_sdiff.mp havoid).2 (mem_union_left _ her)
  · have hRcard (i) : (R i).card ≤
        (C.filter fun c ↦ ¬ (X i ∩ c.edges).Nonempty).card := by
      exact card_image_le
    have hdouble : 2 * ∑ i, (C.filter fun c ↦
        ¬ (X i ∩ c.edges).Nonempty).card = C.card * q := by
      calc
        2 * ∑ i, (C.filter fun c ↦ ¬ (X i ∩ c.edges).Nonempty).card =
            2 * ∑ c ∈ C, (univ.filter fun i ↦
              ¬ (X i ∩ c.edges).Nonempty).card := by
          congr 1
          simp only [card_eq_sum_ones, sum_filter]
          rw [sum_comm]
        _ = ∑ c ∈ C, 2 * (univ.filter fun i ↦
              ¬ (X i ∩ c.edges).Nonempty).card := by rw [mul_sum]
        _ = ∑ _c ∈ C, q := sum_congr rfl fun c hc ↦ bad_count c hc
        _ = C.card * q := by simp
    have hsumR : (∑ i, (R i).card) ≤
        ∑ i, (C.filter fun c ↦ ¬ (X i ∩ c.edges).Nonempty).card :=
      sum_le_sum fun i _ ↦ hRcard i
    have hcq : C.card * q ≤ 2 * q := Nat.mul_le_mul_right q hCcard
    have hsumBad : ∑ i, (C.filter fun c ↦
        ¬ (X i ∩ c.edges).Nonempty).card ≤ q := by omega
    exact hsumR.trans hsumBad
  · intro i c hcL hct hc2
    by_cases hcy : c.center = y
    · have hp (j) : Odd (X j ∩ star g c.center).card ↔ c.center = y :=
        iff_of_true ((ho j c.center).mpr hct) hcy
      have hh := h.contact_hit hg hl h6 hn hu hf hd hdx hcL hct hc2 hr hp hb i
      exact hh.mono (inter_subset_inter subset_union_left (Subset.refl _))
    have hcC : c ∈ C := mem_filter.mpr ⟨hcL, hct, hcy, hc2⟩
    by_cases hh : (X i ∩ c.edges).Nonempty
    · exact hh.mono (inter_subset_inter subset_union_left (Subset.refl _))
    have hlinkR : c.link ∈ R i := mem_image.mpr
      ⟨c, mem_filter.mpr ⟨hcC, hh⟩, rfl⟩
    exact ⟨c.link, mem_inter.mpr ⟨mem_union_right _ hlinkR, (h.incident c hcL).1⟩⟩

end
end RailBridge.Paired
