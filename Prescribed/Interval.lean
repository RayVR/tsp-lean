import Prescribed.Route

/-!
# Routing between two separators

Routing first applies to one separator. It then applies to the interval between two nested separators.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V}

omit [Fintype V] in
private theorem pair_distinct {p q : V} {K : Finset V}
    (hK : K = {p, q}) (hc : K.card = 2) : p ≠ q := by
  intro hpq
  subst q
  rw [hK] at hc
  simp at hc

/-- One separator gives routing from its near shore through one of its two gate vertices. -/
theorem GateCut.route_near_pair (h : GateCut g r Q {p, q} P)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {y : V} (hy : y ∈ Q) :
    ∃ a w, ({a, w} : Finset V) = {p, q} ∧
      ∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some y ∧
        l.getLast? = some a ∧ (∀ v ∈ l, v ∈ insert a Q) ∧
        ∃ u ∈ l, u ∈ Q ∧ Touch g w u := by
  classical
  have hpK : p ∈ ({p, q} : Finset V) := by simp
  have hqK : q ∈ ({p, q} : Finset V) := by simp
  have hpq : p ≠ q := pair_distinct rfl h.size
  have hpQ : p ∉ Q := fun hpQ ↦ disjoint_left.mp h.nq hpQ hpK
  have hqQ : q ∉ Q := fun hqQ ↦ disjoint_left.mp h.nq hqQ hqK
  have hpr : p ≠ r := fun hpr ↦ h.rk (hpr.symm ▸ hpK)
  have hqr : q ≠ r := fun hqr ↦ h.rk (hqr.symm ▸ hqK)
  have hrE : r ∉ Q.erase y := by simp [h.rn]
  have hrCut : (star g r ∩ border g (Q.erase y)).card ≤ 2 := by
    calc
      _ ≤ (star g r ∩ border g Q).card := card_le_card
        (root_border_mono hrE h.rn (erase_subset y Q))
      _ = 2 := h.star_near_border hg h6 hn hl (mem_insert_self _ _)
  have hnear : ∀ u ∈ Q, u ≠ y → ∀ v, Touch g u v →
      v ∈ Q ∨ v = p ∨ v = q ∨ v = r := by
    intro u huQ _ v ht
    rcases h.cover v with hvr | hvQ | hvK | hvP
    · exact Or.inr (Or.inr (Or.inr hvr))
    · exact Or.inl hvQ
    · rw [show ({p, q} : Finset V) = {p, q} from rfl] at hvK
      rcases mem_insert.mp hvK with hvp | hvq
      · exact Or.inr (Or.inl hvp)
      · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp hvq)))
    · exact (h.gap u huQ v hvP ht).elim
  have htp := h.flip.exists_touch_far hg h6 hn hl (mem_insert_of_mem hpK)
  have htq := h.flip.exists_touch_far hg h6 hn hl (mem_insert_of_mem hqK)
  exact route_pair hg hl h6 hn Q y p q r (h.near_joins hg h6 hn hl) hy hpQ hqQ h.rn
    hpq hpr hqr
    (h.star_near_border hg h6 hn hl (mem_insert_of_mem hpK)).le
    (h.star_near_border hg h6 hn hl (mem_insert_of_mem hqK)).le hrCut hnear htp htq
    (h.core_independent hg h6 hn hl (mem_insert_of_mem hpK) (mem_insert_of_mem hqK))

private theorem interval_neighbor
    (h : GateCut g r Q {p, q} P) (g0 : GateCut g r Q₀ {s, b} P₀)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (h1 : Q₀ ∪ {s, b} ⊆ Q) (h2 : P ∪ {p, q} ⊆ P₀)
    {u v : V} (hu : u ∈ Q ∩ P₀) (ht : Touch g u v) :
    v ∈ insert s (Q ∩ P₀) ∨ v = p ∨ v = q ∨ v = b := by
  have hsK : s ∈ ({s, b} : Finset V) := by simp
  have huQ := (mem_inter.mp hu).1
  have huP₀ := (mem_inter.mp hu).2
  have hsP₀ : s ∉ P₀ := fun hsP₀ ↦ disjoint_left.mp g0.fq hsP₀ hsK
  have hchain :
      (Q = Q₀ ∧ ({p, q} : Finset V) = {s, b} ∧ P = P₀) ∨
      (Q ∪ {p, q} ⊆ Q₀ ∧ P₀ ∪ {s, b} ⊆ P) ∨
      (Q₀ ∪ {s, b} ⊆ Q ∧ P ∪ {p, q} ⊆ P₀) :=
    Or.inr (Or.inr ⟨h1, h2⟩)
  rcases h.cover v with hvr | hvQ | hvK | hvP
  · have hur := h.contact_same_side_of_chain g0 hg h6 hn hl hchain (hvr ▸ ht)
    exact (disjoint_left.mp h.nf huQ (hur.mpr huP₀)).elim
  · rcases g0.cover v with hvr | hvQ₀ | hvK₀ | hvP₀
    · have hur := h.contact_same_side_of_chain g0 hg h6 hn hl hchain (hvr ▸ ht)
      exact (disjoint_left.mp h.nf huQ (hur.mpr huP₀)).elim
    · exact (g0.gap v hvQ₀ u huP₀ ht.symm).elim
    · rcases mem_insert.mp hvK₀ with hvs | hvb
      · exact Or.inl (hvs ▸ mem_insert_self s (Q ∩ P₀))
      · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp hvb)))
    · exact Or.inl (mem_insert_of_mem (mem_inter.mpr ⟨hvQ, hvP₀⟩))
  · rcases mem_insert.mp hvK with hvp | hvq
    · exact Or.inr (Or.inl hvp)
    · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp hvq)))
  · exact (h.gap u huQ v hvP ht).elim

private theorem interval_joins
    (h : GateCut g r Q {p, q} P) (g0 : GateCut g r Q₀ {s, b} P₀)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (h1 : Q₀ ∪ {s, b} ⊆ Q) (h2 : P ∪ {p, q} ⊆ P₀) :
    Joins g univ (insert s (Q ∩ P₀)) := by
  classical
  let U := insert s (Q ∩ P₀)
  have hpK : p ∈ ({p, q} : Finset V) := by simp
  have hqK : q ∈ ({p, q} : Finset V) := by simp
  have hsK : s ∈ ({s, b} : Finset V) := by simp
  have hbK : b ∈ ({s, b} : Finset V) := by simp
  have hpq : p ≠ q := pair_distinct rfl h.size
  have hsb : s ≠ b := pair_distinct rfl g0.size
  have hpQ : p ∉ Q := fun hpQ ↦ disjoint_left.mp h.nq hpQ hpK
  have hqQ : q ∉ Q := fun hqQ ↦ disjoint_left.mp h.nq hqQ hqK
  have hsQ : s ∈ Q := h1 (mem_union_right _ hsK)
  have hbQ : b ∈ Q := h1 (mem_union_right _ hbK)
  have hpP₀ : p ∈ P₀ := h2 (mem_union_right _ hpK)
  have hqP₀ : q ∈ P₀ := h2 (mem_union_right _ hqK)
  have hPP₀ : P ⊆ P₀ := fun v hv ↦ h2 (mem_union_left _ hv)
  have hsP₀ : s ∉ P₀ := fun hsP₀ ↦ disjoint_left.mp g0.fq hsP₀ hsK
  have hbP₀ : b ∉ P₀ := fun hbP₀ ↦ disjoint_left.mp g0.fq hbP₀ hbK
  have hps : p ≠ s := fun hps ↦ hsP₀ (hps.symm ▸ hpP₀)
  have hqs : q ≠ s := fun hqs ↦ hsP₀ (hqs.symm ▸ hqP₀)
  have hpU : p ∉ U := by simp [U, hpQ, hps]
  have hqU : q ∉ U := by simp [U, hqQ, hqs]
  have hbU : b ∉ U := by simp [U, hsb.symm, hbP₀]
  have hnear : ∀ u ∈ Q ∩ P₀, ∀ v, Touch g u v →
      v ∈ U ∨ v = p ∨ v = q ∨ v = b := by
    intro u hu v ht
    exact interval_neighbor h g0 hg hl h6 hn h1 h2 hu ht
  rw [joins_iff_cut]
  intro A hAne hAU hdisjA
  have component_false (C : Finset V) (hCne : C.Nonempty) (hCU : C ⊆ U)
      (hsC : s ∉ C) (hdisj : Disjoint univ (across g U C)) : False := by
    have hCI : C ⊆ Q ∩ P₀ := by
      intro v hvC
      rcases mem_insert.mp (hCU hvC) with hvs | hvI
      · exact (hsC (hvs ▸ hvC)).elim
      · exact hvI
    have no_cross {x y : V} (hxU : x ∈ U) (hyU : y ∈ U)
        (hxC : x ∈ C) (hyC : y ∉ C) (ht : Touch g x y) : False := by
      obtain ⟨e, he⟩ := ht.2
      have hends := star_inter_ends ht.1 he
      apply disjoint_left.mp hdisj (mem_univ e)
      rcases hends with hende | hende
      · exact mem_across.mpr ⟨by simpa [hende] using hxU,
          by simpa [hende] using hyU, by simp [hende, hxC, hyC]⟩
      · exact mem_across.mpr ⟨by simpa [hende] using hyU,
          by simpa [hende] using hxU, by simp [hende, hxC, hyC]⟩
    let B := star g b ∩ border g P₀
    let X := star g p ∩ border g Q
    let Y := star g q ∩ border g Q
    have hborder : border g C ⊆ B ∪ X ∪ Y := by
      intro e heC
      have hcross := mem_border.mp heC
      by_cases h1C : (g e).1 ∈ C
      · have h2C : (g e).2 ∉ C := fun h2C ↦ hcross ⟨fun _ ↦ h2C, fun _ ↦ h1C⟩
        have h1I := hCI h1C
        rcases hnear (g e).1 h1I (g e).2 (Touch.ends e (hl e)) with
          h2U | h2p | h2q | h2b
        · exact (no_cross (hCU h1C) h2U h1C h2C
            (Touch.ends e (hl e))).elim
        · have h1p : (g e).1 ≠ p := by simpa [h2p] using hl e
          have heX : e ∈ X := mem_inter.mpr ⟨by simp [star, h2p, h1p],
              mem_border.mpr (by simp [h2p, hpQ, (mem_inter.mp h1I).1])⟩
          exact mem_union_left _ (mem_union_right _ heX)
        · have h1q : (g e).1 ≠ q := by simpa [h2q] using hl e
          have heY : e ∈ Y := mem_inter.mpr ⟨by simp [star, h2q, h1q],
              mem_border.mpr (by simp [h2q, hqQ, (mem_inter.mp h1I).1])⟩
          exact mem_union_right _ heY
        · have h1b : (g e).1 ≠ b := by simpa [h2b] using hl e
          have heB : e ∈ B := mem_inter.mpr ⟨by simp [star, h2b, h1b],
              mem_border.mpr (by simp [h2b, hbP₀, (mem_inter.mp h1I).2])⟩
          exact mem_union_left _ (mem_union_left _ heB)
      · have h2C : (g e).2 ∈ C := Classical.byContradiction fun h2C ↦
            hcross ⟨fun h ↦ (h1C h).elim, fun h ↦ (h2C h).elim⟩
        have h2I := hCI h2C
        rcases hnear (g e).2 h2I (g e).1 (Touch.ends e (hl e)).symm with
          h1U | h1p | h1q | h1b
        · exact (no_cross (hCU h2C) h1U h2C h1C
            (Touch.ends e (hl e)).symm).elim
        · have h2p : (g e).2 ≠ p := by simpa [h1p] using (hl e).symm
          have heX : e ∈ X := mem_inter.mpr ⟨by simp [star, h1p, h2p],
              mem_border.mpr (by simp [h1p, hpQ, (mem_inter.mp h2I).1])⟩
          exact mem_union_left _ (mem_union_right _ heX)
        · have h2q : (g e).2 ≠ q := by simpa [h1q] using (hl e).symm
          have heY : e ∈ Y := mem_inter.mpr ⟨by simp [star, h1q, h2q],
              mem_border.mpr (by simp [h1q, hqQ, (mem_inter.mp h2I).1])⟩
          exact mem_union_right _ heY
        · have h2b : (g e).2 ≠ b := by simpa [h1b] using (hl e).symm
          have heB : e ∈ B := mem_inter.mpr ⟨by simp [star, h1b, h2b],
              mem_border.mpr (by simp [h1b, hbP₀, (mem_inter.mp h2I).2])⟩
          exact mem_union_left _ (mem_union_left _ heB)
    by_cases hC1 : C.card = 1
    · obtain ⟨c, hc⟩ := card_eq_one.mp hC1
      have hcC : c ∈ C := by simp [hc]
      have hcU := hCU hcC
      have hcb : c ≠ b := fun hcb ↦ hbU (hcb ▸ hcU)
      have hcp : c ≠ p := fun hcp ↦ hpU (hcp ▸ hcU)
      have hcq : c ≠ q := fun hcq ↦ hqU (hcq ▸ hcU)
      have hstar : star g c ⊆
          (star g c ∩ star g b) ∪ (star g c ∩ star g p) ∪
            (star g c ∩ star g q) := by
        intro e he
        have heC : e ∈ border g C := by simpa [hc, star, border, hl e] using he
        rcases mem_union.mp (hborder heC) with heBX | heY
        · rcases mem_union.mp heBX with heB | heX
          · exact mem_union_left _ (mem_union_left _
              (mem_inter.mpr ⟨he, (mem_inter.mp heB).1⟩))
          · exact mem_union_left _ (mem_union_right _
              (mem_inter.mpr ⟨he, (mem_inter.mp heX).1⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨he, (mem_inter.mp heY).1⟩)
      have hsimple := h6.simple hg hn
      have hle : (star g c).card ≤ 3 := calc
        _ ≤ ((star g c ∩ star g b) ∪ (star g c ∩ star g p) ∪
            (star g c ∩ star g q)).card := card_le_card hstar
        _ ≤ (star g c ∩ star g b).card + (star g c ∩ star g p).card +
            (star g c ∩ star g q).card := by
              have hxy := card_union_le (star g c ∩ star g b) (star g c ∩ star g p)
              have hz := card_union_le ((star g c ∩ star g b) ∪
                (star g c ∩ star g p)) (star g c ∩ star g q)
              omega
        _ ≤ 3 := by
          have h1 := hsimple c b hcb
          have h2 := hsimple c p hcp
          have h3 := hsimple c q hcq
          omega
      rw [hg.degree c] at hle
      omega
    · have hC2 : 2 ≤ C.card := by
        have := card_pos.mpr hCne
        omega
      have hpC : p ∉ C := fun hpC ↦ hpU (hCU hpC)
      have hqC : q ∉ C := fun hqC ↦ hqU (hCU hqC)
      have hpairComp : ({p, q} : Finset V) ⊆ Cᶜ := by
        intro v hv
        simp only [mem_compl]
        rcases mem_insert.mp hv with hvp | hvq
        · exact hvp ▸ hpC
        · exact mem_singleton.mp hvq ▸ hqC
      have hcomp2 : 2 ≤ Cᶜ.card := by
        calc
          2 = ({p, q} : Finset V).card := (card_pair hpq).symm
          _ ≤ Cᶜ.card := card_le_card hpairComp
      have hC6 : 6 ≤ (border g C).card := by
        rw [card_border_boundary]
        exact h6 C hC2 hcomp2
      have hB2 : B.card = 2 := g0.star_far_border hg h6 hn hl (mem_insert_of_mem hbK)
      have hX2 : X.card = 2 := h.star_near_border hg h6 hn hl (mem_insert_of_mem hpK)
      have hY2 : Y.card = 2 := h.star_near_border hg h6 hn hl (mem_insert_of_mem hqK)
      have hunion6 : (B ∪ X ∪ Y).card ≤ 6 := by
        have hBX := card_union_le B X
        have hBXY := card_union_le (B ∪ X) Y
        omega
      have heq : border g C = B ∪ X ∪ Y :=
        eq_of_subset_of_card_le hborder (hunion6.trans hC6)
      have hBsub : B ⊆ border g C := by
        rw [heq]
        exact subset_union_left.trans subset_union_left
      have hXsub : X ⊆ border g C := by
        rw [heq]
        exact subset_union_right.trans subset_union_left
      have hYsub : Y ⊆ border g C := by rw [heq]; exact subset_union_right
      let R := C ∪ {p, q} ∪ P
      let S := insert s P₀
      have hRsubP₀ : R ⊆ P₀ := by
        intro v hv
        rcases mem_union.mp hv with hv | hvP
        · rcases mem_union.mp hv with hvC | hvK
          · exact (mem_inter.mp (hCI hvC)).2
          · rcases mem_insert.mp hvK with hvp | hvq
            · exact hvp ▸ hpP₀
            · exact mem_singleton.mp hvq ▸ hqP₀
        · exact hPP₀ hvP
      have hRne : R.Nonempty := ⟨p, by simp [R]⟩
      have hRS : R ⊆ S := fun v hv ↦ mem_insert_of_mem (hRsubP₀ hv)
      have hRss : R ⊂ S := _root_.ssubset_iff_subset_ne.mpr ⟨hRS, fun heq ↦
        hsP₀ (hRsubP₀ (heq.symm ▸ mem_insert_self s P₀))⟩
      have hjoinS := g0.insert_far_joins hg h6 hn hl (mem_insert_of_mem hsK)
      apply joins_iff_cut.mp hjoinS R hRne hRss
      rw [disjoint_left]
      intro e _ heAcross
      obtain ⟨h1S, h2S, hneq⟩ := mem_across.mp heAcross
      have side_false {x y : V} (hxR : x ∈ R) (hyS : y ∈ S)
          (hyR : y ∉ R) (ht : Touch g x y) : False := by
        have hyU : y ∈ U := by
          rcases mem_insert.mp hyS with hys | hyP₀
          · exact hys ▸ mem_insert_self s (Q ∩ P₀)
          · rcases h.cover y with hyr | hyQ | hyK | hyP
            · exact (g0.rf (hyr ▸ hyP₀)).elim
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hyQ, hyP₀⟩)
            · exact (hyR (mem_union_left _ (mem_union_right _ hyK))).elim
            · exact (hyR (mem_union_right _ hyP)).elim
        have hyC : y ∉ C := fun hyC ↦ hyR (by simp [R, hyC])
        have hyQ : y ∈ Q := by
          rcases mem_insert.mp hyU with hys | hyI
          · exact hys ▸ hsQ
          · exact (mem_inter.mp hyI).1
        rcases mem_union.mp hxR with hx | hxP
        · rcases mem_union.mp hx with hxC | hxK
          · exact no_cross (hCU hxC) hyU hxC hyC ht
          · rcases mem_insert.mp hxK with hxp | hxq
            · subst x
              obtain ⟨d, hd⟩ := ht.2
              have hends := star_inter_ends ht.1 hd
              have hdX : d ∈ X := mem_inter.mpr ⟨(mem_inter.mp hd).1, mem_border.mpr (by
                rcases hends with hende | hende <;> simp [hende, hpQ, hyQ])⟩
              exact mem_border.mp (hXsub hdX) (by
                rcases hends with hende | hende <;> simp [hende, hpC, hyC])
            · have hxq' : x = q := mem_singleton.mp hxq
              subst x
              obtain ⟨d, hd⟩ := ht.2
              have hends := star_inter_ends ht.1 hd
              have hdY : d ∈ Y := mem_inter.mpr ⟨(mem_inter.mp hd).1, mem_border.mpr (by
                rcases hends with hende | hende <;> simp [hende, hqQ, hyQ])⟩
              exact mem_border.mp (hYsub hdY) (by
                rcases hends with hende | hende <;> simp [hende, hqC, hyC])
        · exact h.gap y hyQ x hxP ht.symm
      by_cases h1R : (g e).1 ∈ R
      · have h2R : (g e).2 ∉ R := fun h2R ↦ hneq ⟨fun _ ↦ h2R, fun _ ↦ h1R⟩
        exact side_false h1R h2S h2R (Touch.ends e (hl e))
      · have h2R : (g e).2 ∈ R := Classical.byContradiction fun h2R ↦
            hneq ⟨fun h ↦ (h1R h).elim, fun h ↦ (h2R h).elim⟩
        exact side_false h2R h1S h1R (Touch.ends e (hl e)).symm
  by_cases hsA : s ∈ A
  · let C := U \ A
    have hCne : C.Nonempty := by
      obtain ⟨v, hvU, hvA⟩ := exists_of_ssubset hAU
      exact ⟨v, mem_sdiff.mpr ⟨hvU, hvA⟩⟩
    have hCU : C ⊆ U := sdiff_subset
    have hsC : s ∉ C := by simp [C, hsA]
    have hdisj : Disjoint univ (across g U C) := by
      rw [disjoint_left] at hdisjA ⊢
      intro e he heC
      apply hdisjA he
      obtain ⟨h1U, h2U, hneC⟩ := mem_across.mp heC
      exact mem_across.mpr ⟨h1U, h2U, by
        simp only [C, mem_sdiff, h1U, h2U, true_and] at hneC ⊢
        tauto⟩
    exact component_false C hCne hCU hsC hdisj
  · exact component_false A hAne hAU.subset hsA hdisjA

/-- Two nested separators give routing through the vertices in the same interval. -/
theorem GateCut.route_interval_pair
    (h : GateCut g r Q {p, q} P) (g0 : GateCut g r Q₀ {s, b} P₀)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (h1 : Q₀ ∪ {s, b} ⊆ Q) (h2 : P ∪ {p, q} ⊆ P₀) :
    ∃ a w, ({a, w} : Finset V) = {p, q} ∧
      ∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some s ∧
        l.getLast? = some a ∧
        (∀ v ∈ l, v ∈ insert a (insert s (Q ∩ P₀))) ∧
        ∃ u ∈ l, u ∈ insert s (Q ∩ P₀) ∧ Touch g w u := by
  classical
  let U := insert s (Q ∩ P₀)
  have hpK : p ∈ ({p, q} : Finset V) := by simp
  have hqK : q ∈ ({p, q} : Finset V) := by simp
  have hsK : s ∈ ({s, b} : Finset V) := by simp
  have hbK : b ∈ ({s, b} : Finset V) := by simp
  have hpq : p ≠ q := pair_distinct rfl h.size
  have hsb : s ≠ b := pair_distinct rfl g0.size
  have hpQ : p ∉ Q := fun hpQ ↦ disjoint_left.mp h.nq hpQ hpK
  have hqQ : q ∉ Q := fun hqQ ↦ disjoint_left.mp h.nq hqQ hqK
  have hsQ : s ∈ Q := h1 (mem_union_right _ hsK)
  have hpP₀ : p ∈ P₀ := h2 (mem_union_right _ hpK)
  have hqP₀ : q ∈ P₀ := h2 (mem_union_right _ hqK)
  have hsP₀ : s ∉ P₀ := fun hsP₀ ↦ disjoint_left.mp g0.fq hsP₀ hsK
  have hbP₀ : b ∉ P₀ := fun hbP₀ ↦ disjoint_left.mp g0.fq hbP₀ hbK
  have hps : p ≠ s := fun hps ↦ hsP₀ (hps.symm ▸ hpP₀)
  have hqs : q ≠ s := fun hqs ↦ hsP₀ (hqs.symm ▸ hqP₀)
  have hpU : p ∉ U := by simp [U, hpQ, hps]
  have hqU : q ∉ U := by simp [U, hqQ, hqs]
  have hbU : b ∉ U := by simp [U, hsb.symm, hbP₀]
  have hpb : p ≠ b := fun hpb ↦
    disjoint_left.mp g0.fq (hpb ▸ hpP₀) hbK
  have hqb : q ≠ b := fun hqb ↦
    disjoint_left.mp g0.fq (hqb ▸ hqP₀) hbK
  have hUQ : U ⊆ Q := by
    intro v hv
    rcases mem_insert.mp hv with hvs | hvI
    · exact hvs ▸ hsQ
    · exact (mem_inter.mp hvI).1
  have hpCut : (star g p ∩ border g U).card ≤ 2 := by
    calc
      _ ≤ (star g p ∩ border g Q).card := card_le_card
        (root_border_mono hpU hpQ hUQ)
      _ = 2 := h.star_near_border hg h6 hn hl (mem_insert_of_mem hpK)
  have hqCut : (star g q ∩ border g U).card ≤ 2 := by
    calc
      _ ≤ (star g q ∩ border g Q).card := card_le_card
        (root_border_mono hqU hqQ hUQ)
      _ = 2 := h.star_near_border hg h6 hn hl (mem_insert_of_mem hqK)
  have hEraseP₀ : U.erase s ⊆ P₀ := by
    intro v hv
    have hvU := (mem_erase.mp hv).2
    rcases mem_insert.mp hvU with hvs | hvI
    · exact ((mem_erase.mp hv).1 hvs).elim
    · exact (mem_inter.mp hvI).2
  have hbErase : b ∉ U.erase s := fun hbErase ↦ hbU (mem_of_mem_erase hbErase)
  have hbCut : (star g b ∩ border g (U.erase s)).card ≤ 2 := by
    calc
      _ ≤ (star g b ∩ border g P₀).card := card_le_card
        (root_border_mono hbErase hbP₀ hEraseP₀)
      _ = 2 := g0.star_far_border hg h6 hn hl (mem_insert_of_mem hbK)
  have hnear : ∀ u ∈ U, u ≠ s → ∀ v, Touch g u v →
      v ∈ U ∨ v = p ∨ v = q ∨ v = b := by
    intro u huU hus v ht
    have huI : u ∈ Q ∩ P₀ := by
      rcases mem_insert.mp huU with hus' | huI
      · exact (hus hus').elim
      · exact huI
    exact interval_neighbor h g0 hg hl h6 hn h1 h2 huI ht
  have contact (x : V) (hxK : x ∈ ({p, q} : Finset V)) (hxP₀ : x ∈ P₀)
      (hxQ : x ∉ Q) : ∃ u ∈ U, Touch g x u := by
    let X := star g x ∩ border g Q
    have hX2 : X.card = 2 := h.star_near_border hg h6 hn hl (mem_insert_of_mem hxK)
    have hxb : x ≠ b := fun hxb ↦
      disjoint_left.mp g0.fq (hxb ▸ hxP₀) hbK
    have hnot : ¬ X ⊆ star g b := by
      intro hsub
      have hsub' : X ⊆ star g x ∩ star g b := fun e he ↦
        mem_inter.mpr ⟨(mem_inter.mp he).1, hsub he⟩
      have hc := (card_le_card hsub').trans (h6.simple hg hn x b hxb)
      rw [hX2] at hc
      omega
    obtain ⟨e, heX, heb⟩ := not_subset.mp hnot
    obtain ⟨hex, heQ⟩ := mem_inter.mp heX
    have finish (u : V) (huQ : u ∈ Q) (heu : e ∈ star g u)
        (ht : Touch g x u) : ∃ u ∈ U, Touch g x u := by
      rcases g0.cover u with hur | huQ₀ | huK₀ | huP₀
      · have hxcore : x ∈ insert r ({p, q} : Finset V) := mem_insert_of_mem hxK
        exact (h.core_independent hg h6 hn hl hxcore (mem_insert_self _ _) (hur ▸ ht)).elim
      · exact (g0.gap u huQ₀ x hxP₀ ht.symm).elim
      · rcases mem_insert.mp huK₀ with hus | hub
        · exact ⟨u, hus ▸ mem_insert_self s (Q ∩ P₀), ht⟩
        · exact (heb (mem_singleton.mp hub ▸ heu)).elim
      · exact ⟨u, mem_insert_of_mem (mem_inter.mpr ⟨huQ, huP₀⟩), ht⟩
    by_cases h1x : (g e).1 = x
    · have huQ : (g e).2 ∈ Q := by
        have h1Q : (g e).1 ∉ Q := h1x ▸ hxQ
        have := mem_border.mp heQ
        tauto
      exact finish (g e).2 huQ (by simp [star, hl e])
        (by simpa [h1x] using Touch.ends e (hl e))
    · have h2x : (g e).2 = x := by
        have hs := hex
        simp only [star, mem_filter, mem_univ, true_and] at hs
        by_cases h2x : (g e).2 = x
        · exact h2x
        · simp [h1x, h2x] at hs
      have huQ : (g e).1 ∈ Q := by
        have h2Q : (g e).2 ∉ Q := h2x ▸ hxQ
        have := mem_border.mp heQ
        tauto
      exact finish (g e).1 huQ (by simp [star, (hl e).symm])
        (by simpa [h2x] using (Touch.ends e (hl e)).symm)
  have htp := contact p hpK hpP₀ hpQ
  have htq := contact q hqK hqP₀ hqQ
  exact route_pair hg hl h6 hn U s p q b (interval_joins h g0 hg hl h6 hn h1 h2)
    (mem_insert_self s (Q ∩ P₀)) hpU hqU hbU hpq hpb hqb hpCut hqCut hbCut hnear
    htp htq (h.core_independent hg h6 hn hl (mem_insert_of_mem hpK)
      (mem_insert_of_mem hqK))

end
end RailBridge.Paired
