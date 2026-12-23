import Prescribed.Partition
import PairLift

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {Q K P A L B : Finset V}

omit [Fintype V] [DecidableEq E] in
theorem card_border_boundary (U : Finset V) :
    (border g U).card = boundary g (fun v => decide (v ∈ U)) := by
  rw [border, boundary, card_filter]
  apply sum_congr rfl
  intro e _
  unfold jump
  by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;> simp [h1, h2]

omit [Fintype V] [DecidableEq E] in
theorem star_left (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    e ∈ star g (g e).1 := by
  simp [star, (hl e).symm]

omit [Fintype V] [DecidableEq E] in
theorem star_right (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    e ∈ star g (g e).2 := by
  simp [star, hl e]

omit [Fintype V] in
private theorem GateCut.border_subset_core (h : GateCut g r Q K P)
    (hl : ∀ e, (g e).1 ≠ (g e).2) :
    border g Q ⊆ (insert r K).biUnion (star g) := by
  intro e he
  have hx := mem_border.mp he
  by_cases hq : (g e).1 ∈ Q
  · have hnq : (g e).2 ∉ Q := fun hq' => hx ⟨fun _ => hq', fun _ => hq⟩
    rcases h.cover (g e).2 with hr | hq' | hk | hp
    · exact mem_biUnion.mpr ⟨r, mem_insert_self _ _, hr ▸ star_right hl e⟩
    · exact (hnq hq').elim
    · exact mem_biUnion.mpr ⟨_, mem_insert_of_mem hk, star_right hl e⟩
    · exact (h.gap _ hq _ hp (Touch.ends e (hl e))).elim
  · have hq' : (g e).2 ∈ Q := Classical.byContradiction fun hnq => hx ⟨fun h => (hq h).elim,
      fun h => (hnq h).elim⟩
    rcases h.cover (g e).1 with hr | hQ | hk | hp
    · exact mem_biUnion.mpr ⟨r, mem_insert_self _ _, hr ▸ star_left hl e⟩
    · exact (hq hQ).elim
    · exact mem_biUnion.mpr ⟨_, mem_insert_of_mem hk, star_left hl e⟩
    · exact (h.gap _ hq' _ hp (Touch.ends e (hl e)).symm).elim

omit [Fintype V] in
private theorem GateCut.border_disjoint (h : GateCut g r Q K P)
    (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Disjoint (border g Q) (border g P) := by
  rw [disjoint_left]
  intro e hQ hP
  have hq := mem_border.mp hQ
  have hp := mem_border.mp hP
  by_cases hq1 : (g e).1 ∈ Q
  · have hq2 : (g e).2 ∉ Q := fun h => hq ⟨fun _ => h, fun _ => hq1⟩
    by_cases hp1 : (g e).1 ∈ P
    · exact disjoint_left.mp h.nf hq1 hp1
    have hp2 : (g e).2 ∈ P := Classical.byContradiction fun hn => hp ⟨fun h => (hp1 h).elim,
      fun h => (hn h).elim⟩
    exact h.gap _ hq1 _ hp2 (Touch.ends e (hl e))
  · have hq2 : (g e).2 ∈ Q := Classical.byContradiction fun hn => hq ⟨fun h => (hq1 h).elim,
      fun h => (hn h).elim⟩
    by_cases hp1 : (g e).1 ∈ P
    · exact h.gap _ hq2 _ hp1 (Touch.ends e (hl e)).symm
    have hp2 : (g e).2 ∈ P := Classical.byContradiction fun hn => hp ⟨fun h => (hp1 h).elim,
      fun h => (hn h).elim⟩
    exact disjoint_left.mp h.nf hq2 hp2

private theorem GateCut.side_two (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    2 ≤ Q.card := by
  apply Classical.byContradiction
  intro hh
  push_neg at hh
  obtain ⟨q, hq⟩ := h.near
  have hcard : Q.card = 1 := by
    have := card_pos.mpr h.near
    omega
  obtain ⟨q', hQ⟩ := card_eq_one.mp hcard
  have hqq : q = q' := by simpa [hQ] using hq
  subst q'
  have hs : (insert r K).card = 3 := by rw [card_insert_of_not_mem h.rk, h.size]
  have hsub : star g q ⊆ (insert r K).biUnion (fun v => star g q ∩ star g v) := by
    intro e he
    have heQ : e ∈ border g Q := by
      rw [hQ] at hq ⊢
      simpa [border, star, hl e] using he
    obtain ⟨v, hv, hev⟩ := mem_biUnion.mp (h.border_subset_core hl heQ)
    exact mem_biUnion.mpr ⟨v, hv, mem_inter.mpr ⟨he, hev⟩⟩
  have hsimple := h6.simple hg hn
  have hle : (star g q).card ≤ (insert r K).card := by
    calc
      (star g q).card ≤ ((insert r K).biUnion (fun v => star g q ∩ star g v)).card :=
        card_le_card hsub
      _ ≤ ∑ v ∈ insert r K, (star g q ∩ star g v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ insert r K, 1 := by
        apply sum_le_sum
        intro v hv
        have hqv : q ≠ v := by
          rcases mem_insert.mp hv with rfl | hv
          · exact fun hqr => h.rn (hqr ▸ hq)
          exact fun hqv => disjoint_left.mp h.nq hq (hqv ▸ hv)
        exact hsimple q v hqv
      _ = (insert r K).card := by simp
  rw [hg.degree q, hs] at hle
  omega

theorem GateCut.near_two (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    2 ≤ Q.card :=
  h.side_two hg h6 hn hl

theorem GateCut.far_two (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    2 ≤ P.card :=
  h.flip.side_two hg h6 hn hl

private theorem GateCut.border_six (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (border g Q).card = 6 ∧ (border g P).card = 6 := by
  have hKQ : K ⊆ Qᶜ := by
    intro v hv
    simp only [mem_compl]
    exact fun hq => disjoint_left.mp h.nq hq hv
  have hKP : K ⊆ Pᶜ := by
    intro v hv
    simp only [mem_compl]
    exact fun hp => disjoint_left.mp h.fq hp hv
  have hQ6 : 6 ≤ (border g Q).card := by
    rw [card_border_boundary]
    apply h6 Q (h.near_two hg h6 hn hl)
    calc 2 = K.card := h.size.symm
      _ ≤ Qᶜ.card := card_le_card hKQ
  have hP6 : 6 ≤ (border g P).card := by
    rw [card_border_boundary]
    apply h6 P (h.far_two hg h6 hn hl)
    calc 2 = K.card := h.size.symm
      _ ≤ Pᶜ.card := card_le_card hKP
  have hcore : (insert r K).card = 3 := by rw [card_insert_of_not_mem h.rk, h.size]
  have hle : (border g Q).card + (border g P).card ≤ 12 := by
    rw [← card_union_of_disjoint (h.border_disjoint hl)]
    calc
      ((border g Q) ∪ border g P).card ≤ ((insert r K).biUnion (star g)).card := by
        apply card_le_card
        exact union_subset (h.border_subset_core hl) (h.flip.border_subset_core hl)
      _ ≤ ∑ v ∈ insert r K, (star g v).card := card_biUnion_le
      _ = 12 := by simp_rw [hg.degree]; simp [hcore]
  omega

theorem GateCut.near_border (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (border g Q).card = 6 :=
  (h.border_six hg h6 hn hl).1

theorem GateCut.far_border (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (border g P).card = 6 :=
  (h.border_six hg h6 hn hl).2

theorem GateCut.core_stars (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (insert r K).biUnion (star g) = border g Q ∪ border g P := by
  have hsub : border g Q ∪ border g P ⊆ (insert r K).biUnion (star g) :=
    union_subset (h.border_subset_core hl) (h.flip.border_subset_core hl)
  apply (eq_of_subset_of_card_le hsub ?_).symm
  have hb := h.border_six hg h6 hn hl
  rw [card_union_of_disjoint (h.border_disjoint hl), hb.1, hb.2]
  calc
    ((insert r K).biUnion (star g)).card ≤ ∑ v ∈ insert r K, (star g v).card :=
      card_biUnion_le
    _ = 12 := by
      simp_rw [hg.degree]
      simp [card_insert_of_not_mem h.rk, h.size]

theorem GateCut.core_independent (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {u v : V} (hu : u ∈ insert r K) (hv : v ∈ insert r K) :
    ¬ Touch g u v := by
  intro ht
  have huv := ht.1
  obtain ⟨e, he⟩ := ht.2
  obtain ⟨heu, hev⟩ := mem_inter.mp he
  have hec : e ∈ (insert r K).biUnion (star g) := mem_biUnion.mpr ⟨u, hu, heu⟩
  rw [h.core_stars hg h6 hn hl] at hec
  rcases mem_union.mp hec with heQ | heP
  · have hqu : u ∉ Q := by
      rcases mem_insert.mp hu with rfl | hu
      · exact h.rn
      exact fun hQ => disjoint_left.mp h.nq hQ hu
    have hqv : v ∉ Q := by
      rcases mem_insert.mp hv with rfl | hv
      · exact h.rn
      exact fun hQ => disjoint_left.mp h.nq hQ hv
    exact mem_border.mp heQ (by
      have hu' := heu
      have hv' := hev
      simp only [star, mem_filter, mem_univ, true_and] at hu' hv'
      by_cases h1 : (g e).1 = u <;> by_cases h2 : (g e).2 = u <;>
        by_cases h3 : (g e).1 = v <;> by_cases h4 : (g e).2 = v <;>
        simp_all)
  · have hpu : u ∉ P := by
      rcases mem_insert.mp hu with rfl | hu
      · exact h.rf
      exact fun hP => disjoint_left.mp h.fq hP hu
    have hpv : v ∉ P := by
      rcases mem_insert.mp hv with rfl | hv
      · exact h.rf
      exact fun hP => disjoint_left.mp h.fq hP hv
    exact mem_border.mp heP (by
      have hu' := heu
      have hv' := hev
      simp only [star, mem_filter, mem_univ, true_and] at hu' hv'
      by_cases h1 : (g e).1 = u <;> by_cases h2 : (g e).2 = u <;>
        by_cases h3 : (g e).1 = v <;> by_cases h4 : (g e).2 = v <;>
        simp_all)

omit [Fintype V] in
theorem moved_border (S : Finset V) {v : V} (hv : v ∉ S) :
    (border g (insert v S)).card + 2 * (star g v ∩ border g S).card =
      (border g S).card + (star g v).card := by
  have heq : border g (insert v S) =
      (border g S \ star g v) ∪ (star g v \ border g S) := by
    ext e
    by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;>
      simp [mem_border, star, h1, h2, hv]
  have hd : Disjoint (border g S \ star g v) (star g v \ border g S) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  rw [heq, card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter (border g S) (star g v)
  have h2 := card_sdiff_add_card_inter (star g v) (border g S)
  rw [inter_comm] at h1
  omega

private theorem GateCut.side_inter_le_two (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    (star g v ∩ border g Q).card ≤ 2 := by
  have hvQ : v ∉ Q := by
    rcases mem_insert.mp hv with rfl | hvK
    · exact h.rn
    exact fun hvQ => disjoint_left.mp h.nq hvQ hvK
  have hvP : v ∉ P := by
    rcases mem_insert.mp hv with rfl | hvK
    · exact h.rf
    exact fun hvP => disjoint_left.mp h.fq hvP hvK
  have hPsub : P ⊆ (insert v Q)ᶜ := by
    intro w hw
    simp only [mem_compl, mem_insert]
    exact fun hw' => hw'.elim (fun heq => hvP (heq ▸ hw))
      (fun hwQ => disjoint_left.mp h.nf hwQ hw)
  have hi6 : 6 ≤ (border g (insert v Q)).card := by
    rw [card_border_boundary]
    apply h6
    · exact (h.near_two hg h6 hn hl).trans (card_le_card (subset_insert v Q))
    · exact (h.far_two hg h6 hn hl).trans (card_le_card hPsub)
  have hm := moved_border (g := g) Q hvQ
  rw [h.near_border hg h6 hn hl, hg.degree v] at hm
  omega

theorem GateCut.star_near_border (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    (star g v ∩ border g Q).card = 2 := by
  have hleQ := h.side_inter_le_two hg h6 hn hl hv
  have hleP := h.flip.side_inter_le_two hg h6 hn hl hv
  have hsub : star g v ⊆ border g Q ∪ border g P := by
    intro e he
    have hec : e ∈ (insert r K).biUnion (star g) := mem_biUnion.mpr ⟨v, hv, he⟩
    rwa [h.core_stars hg h6 hn hl] at hec
  have heq : star g v = (star g v ∩ border g Q) ∪ (star g v ∩ border g P) := by
    apply Subset.antisymm
    · intro e he
      rcases mem_union.mp (hsub he) with hQ | hP
      · exact mem_union_left _ (mem_inter.mpr ⟨he, hQ⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨he, hP⟩)
    exact union_subset inter_subset_left inter_subset_left
  have hd : Disjoint (star g v ∩ border g Q) (star g v ∩ border g P) :=
    (h.border_disjoint hl).mono inter_subset_right inter_subset_right
  have hc := congrArg Finset.card heq
  rw [card_union_of_disjoint hd, hg.degree v] at hc
  omega

theorem GateCut.star_far_border (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    (star g v ∩ border g P).card = 2 := by
  exact h.flip.star_near_border hg h6 hn hl hv

omit [Fintype V] in
theorem border_partition {S T : Finset V} (hTS : T ⊆ S)
    (hd : Disjoint (univ : Finset E) (across g S T)) :
    Disjoint (border g T) (border g (S \ T)) ∧
      border g T ∪ border g (S \ T) = border g S := by
  have hsame (e : E) (h1 : (g e).1 ∈ S) (h2 : (g e).2 ∈ S) :
      ((g e).1 ∈ T ↔ (g e).2 ∈ T) := by
    apply Classical.byContradiction
    intro hn
    exact disjoint_left.mp hd (mem_univ e)
      (mem_across.mpr ⟨h1, h2, hn⟩)
  constructor
  · rw [disjoint_left]
    intro e heT heD
    have ht := mem_border.mp heT
    have hs := mem_border.mp heD
    have hT1 : (g e).1 ∈ T → (g e).1 ∈ S := fun h => hTS h
    have hT2 : (g e).2 ∈ T → (g e).2 ∈ S := fun h => hTS h
    by_cases h1S : (g e).1 ∈ S <;> by_cases h2S : (g e).2 ∈ S <;>
      by_cases h1T : (g e).1 ∈ T <;> by_cases h2T : (g e).2 ∈ T <;>
      simp_all
  · ext e
    have hT1 : (g e).1 ∈ T → (g e).1 ∈ S := fun h => hTS h
    have hT2 : (g e).2 ∈ T → (g e).2 ∈ S := fun h => hTS h
    by_cases h1S : (g e).1 ∈ S <;> by_cases h2S : (g e).2 ∈ S <;>
      by_cases h1T : (g e).1 ∈ T <;> by_cases h2T : (g e).2 ∈ T <;>
      simp_all [mem_border]

theorem GateCut.near_joins (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Joins g univ Q := by
  rw [joins_iff_cut]
  intro T hT hTQ hd
  have hD : (Q \ T).Nonempty := by
    obtain ⟨v, hvQ, hvT⟩ := exists_of_ssubset hTQ
    exact ⟨v, mem_sdiff.mpr ⟨hvQ, hvT⟩⟩
  obtain ⟨u, hu⟩ := hT
  obtain ⟨v, hv⟩ := hD
  have hT4 : 4 ≤ (border g T).card := by
    rw [card_border_boundary]
    exact hg.cuts (fun w => decide (w ∈ T))
      ⟨u, v, by simp [(mem_sdiff.mp hv).2, hu]⟩
  have hD4 : 4 ≤ (border g (Q \ T)).card := by
    rw [card_border_boundary]
    exact hg.cuts (fun w => decide (w ∈ Q \ T))
      ⟨v, u, by simp [hv, hu, hTQ.subset hu]⟩
  obtain ⟨hdisj, heq⟩ := border_partition hTQ.subset hd
  have hc := congrArg Finset.card heq
  rw [card_union_of_disjoint hdisj, h.near_border hg h6 hn hl] at hc
  omega

theorem GateCut.far_joins (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Joins g univ P := by
  exact h.flip.near_joins hg h6 hn hl

omit [Fintype V] in
private theorem common_star_ends {u v : V} (huv : u ≠ v) {e : E}
    (he : e ∈ star g u ∩ star g v) :
    g e = (u, v) ∨ g e = (v, u) := by
  rcases star_inter_ends huv he with h | h
  · exact Or.inl (Prod.ext h.1 h.2)
  · exact Or.inr (Prod.ext h.1 h.2)

theorem GateCut.exists_touch_far (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    ∃ p ∈ P, Touch g v p := by
  have hc := h.star_far_border hg h6 hn hl hv
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (star g v ∩ border g P).card by omega)
  obtain ⟨hev, heP⟩ := mem_inter.mp he
  have hvP : v ∉ P := by
    rcases mem_insert.mp hv with rfl | hvK
    · exact h.rf
    exact fun hvP => disjoint_left.mp h.fq hvP hvK
  have hcross := mem_border.mp heP
  by_cases h1 : (g e).1 = v
  · have hp : (g e).2 ∈ P := by
      have : (g e).1 ∉ P := h1 ▸ hvP
      tauto
    refine ⟨(g e).2, hp, ?_⟩
    simpa [h1] using Touch.ends e (hl e)
  · have h2 : (g e).2 = v := by
      have hs := hev
      simp only [star, mem_filter, mem_univ, true_and] at hs
      by_cases h2 : (g e).2 = v
      · exact h2
      simp [h1, h2] at hs
    have hp : (g e).1 ∈ P := by
      have : (g e).2 ∉ P := h2 ▸ hvP
      tauto
    refine ⟨(g e).1, hp, ?_⟩
    simpa [h2] using (Touch.ends e (hl e)).symm

omit [Fintype V] in
theorem joins_insert_of_touch {S : Finset V} {v p : V}
    (hj : Joins g univ S) (hp : p ∈ S) (ht : Touch g v p) :
    Joins g univ (insert v S) := by
  obtain ⟨e, he⟩ := ht.2
  have hende := common_star_ends ht.1 he
  intro a ha b hb f hf
  have heq : f v = f p := by
    have hi : e ∈ univ ∩ inside g (insert v S) := by
      rw [mem_inter]
      refine ⟨mem_univ _, mem_inside.mpr ?_⟩
      rcases hende with h | h <;> simp [h, hp]
    have heq := hf e hi
    rcases hende with h | h
    · simpa [h] using heq
    · simpa [h] using heq.symm
  have hconst (x : V) (hx : x ∈ insert v S) : f v = f x := by
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    exact heq.trans (hj p hp x hx f fun d hd => hf d (mem_inter.mpr ⟨(mem_inter.mp hd).1,
      mem_inside.mpr ⟨mem_insert_of_mem (mem_inside.mp (mem_inter.mp hd).2).1,
        mem_insert_of_mem (mem_inside.mp (mem_inter.mp hd).2).2⟩⟩))
  exact (hconst a ha).symm.trans (hconst b hb)

theorem GateCut.insert_far_joins (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    Joins g univ (insert v P) := by
  obtain ⟨p, hp, ht⟩ := h.exists_touch_far hg h6 hn hl hv
  exact joins_insert_of_touch (h.far_joins hg h6 hn hl) hp ht

theorem GateCut.insert_near_joins (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ insert r K) :
    Joins g univ (insert v Q) := by
  exact h.flip.insert_far_joins hg h6 hn hl hv

omit [Fintype V] in
theorem GateCut.connected_side (h : GateCut g r A L B)
    (hl : ∀ e, (g e).1 ≠ (g e).2) {S : Finset V} (hj : Joins g univ S)
    (hne : S.Nonempty) (hcore : Disjoint S (insert r L)) :
    S ⊆ A ∨ S ⊆ B := by
  obtain ⟨s, hs⟩ := hne
  have side (v : V) (hv : v ∈ S) : v ∈ A ∨ v ∈ B := by
    rcases h.cover v with hvr | hvA | hvL | hvB
    · exact (disjoint_left.mp hcore hv (by simp [hvr])).elim
    · exact Or.inl hvA
    · exact (disjoint_left.mp hcore hv (mem_insert_of_mem hvL)).elim
    · exact Or.inr hvB
  have same (u : V) (hu : u ∈ S) : (s ∈ A ↔ u ∈ A) := by
    have heq := hj s hs u hu (fun v => decide (v ∈ A)) (by
      intro e he
      obtain ⟨heU, heS⟩ := mem_inter.mp he
      obtain ⟨h1S, h2S⟩ := mem_inside.mp heS
      rcases side _ h1S with h1A | h1B <;> rcases side _ h2S with h2A | h2B
      · simp [h1A, h2A]
      · exact (h.gap _ h1A _ h2B (Touch.ends e (hl e))).elim
      · exact (h.gap _ h2A _ h1B (Touch.ends e (hl e)).symm).elim
      · have h1n : (g e).1 ∉ A := fun ha => disjoint_left.mp h.nf ha h1B
        have h2n : (g e).2 ∉ A := fun ha => disjoint_left.mp h.nf ha h2B
        simp [h1n, h2n])
    exact decide_eq_decide.mp heq
  rcases side s hs with hsA | hsB
  · exact Or.inl fun u hu => (same u hu).mp hsA
  · exact Or.inr fun u hu => by
      rcases side u hu with huA | huB
      · exact (disjoint_left.mp h.nf ((same u hu).mpr huA) hsB).elim
      · exact huB

omit [Fintype V] in
private theorem GateCut.side_disjoint_core (h : GateCut g r Q K P) :
    Disjoint Q (insert r K) := by
  rw [disjoint_left]
  intro v hvQ hv
  rcases mem_insert.mp hv with rfl | hvK
  · exact h.rn hvQ
  exact disjoint_left.mp h.nq hvQ hvK

theorem GateCut.eq_of_pair_eq (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hKL : K = L)
    {y : V} (hyQ : y ∈ Q) (hyA : y ∈ A) :
    Q = A ∧ K = L ∧ P = B := by
  subst L
  have hQA := j.connected_side hl (h.near_joins hg h6 hn hl) h.near h.side_disjoint_core
  have hAQ := h.connected_side hl (j.near_joins hg h6 hn hl) j.near j.side_disjoint_core
  have hQsub : Q ⊆ A := hQA.resolve_right fun hQB => disjoint_left.mp j.nf hyA (hQB hyQ)
  have hAsub : A ⊆ Q := hAQ.resolve_right fun hAP => disjoint_left.mp h.nf hyQ (hAP hyA)
  have hQAeq : Q = A := Subset.antisymm hQsub hAsub
  refine ⟨hQAeq, rfl, ?_⟩
  ext v
  constructor
  · intro hvP
    rcases j.cover v with hvr | hvA | hvK | hvB
    · exact (h.rf (hvr ▸ hvP)).elim
    · exact (disjoint_left.mp h.nf (hQAeq ▸ hvA) hvP).elim
    · exact (disjoint_left.mp h.fq hvP hvK).elim
    · exact hvB
  · intro hvB
    rcases h.cover v with hvr | hvQ | hvK | hvP
    · exact (j.rf (hvr ▸ hvB)).elim
    · exact (disjoint_left.mp j.nf (hQAeq.symm ▸ hvQ) hvB).elim
    · exact (disjoint_left.mp j.fq hvB hvK).elim
    · exact hvP

omit [Fintype V] in
theorem root_border_mono {S T : Finset V} (hrS : r ∉ S) (hrT : r ∉ T)
    (hST : S ⊆ T) :
    star g r ∩ border g S ⊆ star g r ∩ border g T := by
  intro e he
  obtain ⟨her, heS⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨her, ?_⟩
  have hs := mem_border.mp heS
  have hr := her
  simp only [star, mem_filter, mem_univ, true_and] at hr
  by_cases h1 : (g e).1 = r
  · have h2S : (g e).2 ∈ S := by
      have h1S : (g e).1 ∉ S := h1 ▸ hrS
      tauto
    exact mem_border.mpr (by simp [h1, hrT, hST h2S])
  · have h2 : (g e).2 = r := by
      by_cases h2 : (g e).2 = r
      · exact h2
      simp [h1, h2] at hr
    have h1S : (g e).1 ∈ S := by
      have h2S : (g e).2 ∉ S := h2 ▸ hrS
      tauto
    exact mem_border.mpr (by simp [h2, hrT, hST h1S])

theorem GateCut.contact_same_side_of_chain
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : (Q = A ∧ K = L ∧ P = B) ∨
      (Q ∪ K ⊆ A ∧ B ∪ L ⊆ P) ∨
      (A ∪ L ⊆ Q ∧ P ∪ K ⊆ B))
    {x : V} (hx : Touch g x r) :
    x ∈ P ↔ x ∈ B := by
  rcases hc with heq | hnested | hnested
  · rw [heq.2.2]
  · obtain ⟨hQA, hBP⟩ := hnested
    constructor
    · intro hxP
      rcases j.cover x with hxr | hxA | hxL | hxB
      · exact (hx.1 (hxr.trans rfl)).elim
      · obtain ⟨e, he⟩ := hx.2
        have he' : e ∈ star g r ∩ star g x := by simpa [inter_comm] using he
        obtain ⟨her, hex⟩ := mem_inter.mp he'
        have heQnot : e ∉ border g Q := by
          intro heQ
          have hends := common_star_ends hx.1 he
          have hxQ : x ∈ Q := by
            rcases hends with heq | heq <;> simpa [mem_border, heq, h.rn] using heQ
          exact disjoint_left.mp h.nf hxQ hxP
        have heA : e ∈ border g A := by
          have hends := common_star_ends hx.1 he
          rcases hends with heq | heq <;> simp [mem_border, heq, j.rn, hxA]
        have hmono := root_border_mono (g := g) h.rn j.rn
          (subset_union_left.trans hQA)
        have hcardQ := h.star_near_border hg h6 hn hl (mem_insert_self _ _)
        have hcardA := j.star_near_border hg h6 hn hl (mem_insert_self _ _)
        have heqset := eq_of_subset_of_card_le hmono (by rw [hcardQ, hcardA])
        have hemem : e ∈ star g r ∩ border g A := mem_inter.mpr ⟨her, heA⟩
        rw [← heqset] at hemem
        exact (heQnot (mem_inter.mp hemem).2).elim
      · have hxcore : x ∈ insert r L := mem_insert_of_mem hxL
        exact (j.core_independent hg h6 hn hl hxcore (mem_insert_self _ _) hx).elim
      · exact hxB
    · exact fun hxB => hBP (mem_union_left _ hxB)
  · obtain ⟨hAQ, hPB⟩ := hnested
    constructor
    · exact fun hxP => hPB (mem_union_left _ hxP)
    · intro hxB
      rcases h.cover x with hxr | hxQ | hxK | hxP
      · exact (hx.1 (hxr.trans rfl)).elim
      · obtain ⟨e, he⟩ := hx.2
        have he' : e ∈ star g r ∩ star g x := by simpa [inter_comm] using he
        obtain ⟨her, hex⟩ := mem_inter.mp he'
        have heAnot : e ∉ border g A := by
          intro heA
          have hends := common_star_ends hx.1 he
          have hxA : x ∈ A := by
            rcases hends with heq | heq <;> simpa [mem_border, heq, j.rn] using heA
          exact disjoint_left.mp j.nf hxA hxB
        have heQ : e ∈ border g Q := by
          have hends := common_star_ends hx.1 he
          rcases hends with heq | heq <;> simp [mem_border, heq, h.rn, hxQ]
        have hmono := root_border_mono (g := g) j.rn h.rn
          (subset_union_left.trans hAQ)
        have hcardA := j.star_near_border hg h6 hn hl (mem_insert_self _ _)
        have hcardQ := h.star_near_border hg h6 hn hl (mem_insert_self _ _)
        have heqset := eq_of_subset_of_card_le hmono (by rw [hcardA, hcardQ])
        have hemem : e ∈ star g r ∩ border g Q := mem_inter.mpr ⟨her, heQ⟩
        rw [← heqset] at hemem
        exact (heAnot (mem_inter.mp hemem).2).elim
      · have hxcore : x ∈ insert r K := mem_insert_of_mem hxK
        exact (h.core_independent hg h6 hn hl hxcore (mem_insert_self _ _) hx).elim
      · exact hxP

private theorem overlapping_pairs_oriented
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v w z : V} (hK : K = {v, w}) (hL : L = {z, w})
    (hvz : v ≠ z)
    (hPA : insert v P ⊆ A) : False := by
  have hvK : v ∈ K := by simp [hK]
  have hwK : w ∈ K := by simp [hK]
  have hzL : z ∈ L := by simp [hL]
  have hwL : w ∈ L := by simp [hL]
  have hBsub : B ⊆ Q \ {z} := by
    intro b hb
    have hbA : b ∉ A := fun hbA => disjoint_left.mp j.nf hbA hb
    have hbL : b ∉ L := fun hbL => disjoint_left.mp j.fq hb hbL
    have hbP : b ∉ P := fun hbP => hbA (hPA (mem_insert_of_mem hbP))
    have hbK : b ∉ K := by
      intro hbK
      rw [hK] at hbK
      rcases mem_insert.mp hbK with hbv | hbw
      · exact hbA (hPA (by simp [hbv]))
      · exact hbL (by simp [hL, hbw])
    have hbQ : b ∈ Q := by
      rcases h.cover b with hbr | hbQ | hbK' | hbP'
      · exact (j.rf (hbr ▸ hb)).elim
      · exact hbQ
      · exact (hbK hbK').elim
      · exact (hbP hbP').elim
    exact mem_sdiff.mpr ⟨hbQ, by
      simp only [mem_singleton]
      exact fun hbz => hbL (hbz ▸ hzL)⟩
  have hBr : star g r ∩ border g B = star g r ∩ border g Q := by
    apply eq_of_subset_of_card_le (root_border_mono j.rf h.rn (hBsub.trans sdiff_subset))
    rw [j.star_far_border hg h6 hn hl (mem_insert_self _ _),
      h.star_near_border hg h6 hn hl (mem_insert_self _ _)]
  have hwB : w ∉ B := fun hwB => disjoint_left.mp j.fq hwB hwL
  have hwQ : w ∉ Q := fun hwQ => disjoint_left.mp h.nq hwQ hwK
  have hBw : star g w ∩ border g B = star g w ∩ border g Q := by
    apply eq_of_subset_of_card_le
      (root_border_mono (g := g) (r := w) hwB hwQ (hBsub.trans sdiff_subset))
    rw [j.star_far_border hg h6 hn hl (mem_insert_of_mem hwL),
      h.star_near_border hg h6 hn hl (mem_insert_of_mem hwK)]
  let R := (Q \ B) \ {z}
  have hRA : R ⊆ A := by
    intro a ha
    have haQ := (mem_sdiff.mp (mem_sdiff.mp ha).1).1
    have haB := (mem_sdiff.mp (mem_sdiff.mp ha).1).2
    have haz : a ≠ z := by simpa using (mem_sdiff.mp ha).2
    rcases j.cover a with har | haA | haL | haB'
    · exact (h.rn (har ▸ haQ)).elim
    · exact haA
    · rw [hL] at haL
      rcases mem_insert.mp haL with haz' | haw
      · exact (haz haz').elim
      · exact (hwQ (mem_singleton.mp haw ▸ haQ)).elim
    · exact (haB haB').elim
  have hborder : border g R ⊆
      (star g v ∩ border g Q) ∪ (star g z ∩ border g A) := by
    intro e heR
    have hcross := mem_border.mp heR
    by_cases h1R : (g e).1 ∈ R
    · have h2R : (g e).2 ∉ R := fun h => hcross ⟨fun _ => h, fun _ => h1R⟩
      have h1Q := (mem_sdiff.mp (mem_sdiff.mp h1R).1).1
      have h1A := hRA h1R
      rcases h.cover (g e).2 with h2r | h2Q | h2K | h2P
      · have heBr : e ∈ star g r ∩ border g Q := by
          refine mem_inter.mpr ⟨h2r ▸ star_right hl e, mem_border.mpr ?_⟩
          simp [h2r, h.rn, h1Q]
        rw [← hBr] at heBr
        have h1B : (g e).1 ∈ B := by
          have := mem_border.mp (mem_inter.mp heBr).2
          simp [h2r, j.rf] at this
          exact this
        exact ((mem_sdiff.mp (mem_sdiff.mp h1R).1).2 h1B).elim
      · by_cases h2B : (g e).2 ∈ B
        · exact (j.gap _ h1A _ h2B (Touch.ends e (hl e))).elim
        have h2z : (g e).2 = z := by
          by_contra hnz
          exact h2R (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2Q, h2B⟩, by simp [hnz]⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨h2z ▸ star_right hl e,
          mem_border.mpr (by
            have hzA : z ∉ A := fun hzA => disjoint_left.mp j.nq hzA hzL
            simp [h2z, h1A, hzA])⟩)
      · rw [hK] at h2K
        rcases mem_insert.mp h2K with h2v | h2w
        · exact mem_union_left _ (mem_inter.mpr ⟨h2v ▸ star_right hl e,
            mem_border.mpr (by
              have hvQ : v ∉ Q := fun hvQ => disjoint_left.mp h.nq hvQ hvK
              simp [h2v, h1Q, hvQ])⟩)
        · have h2w' : (g e).2 = w := mem_singleton.mp h2w
          have heBw : e ∈ star g w ∩ border g Q := by
            exact mem_inter.mpr ⟨h2w' ▸ star_right hl e,
              mem_border.mpr (by simp [h2w', h1Q, hwQ])⟩
          rw [← hBw] at heBw
          have h1B : (g e).1 ∈ B := by
            have := mem_border.mp (mem_inter.mp heBw).2
            simp [h2w', hwB] at this
            exact this
          exact ((mem_sdiff.mp (mem_sdiff.mp h1R).1).2 h1B).elim
      · exact (h.gap _ h1Q _ h2P (Touch.ends e (hl e))).elim
    · have h2R : (g e).2 ∈ R := Classical.byContradiction fun h2R =>
        hcross ⟨fun h => (h1R h).elim, fun h => (h2R h).elim⟩
      have h2Q := (mem_sdiff.mp (mem_sdiff.mp h2R).1).1
      have h2A := hRA h2R
      rcases h.cover (g e).1 with h1r | h1Q | h1K | h1P
      · have heBr : e ∈ star g r ∩ border g Q := by
          refine mem_inter.mpr ⟨h1r ▸ star_left hl e, mem_border.mpr ?_⟩
          simp [h1r, h.rn, h2Q]
        rw [← hBr] at heBr
        have h2B : (g e).2 ∈ B := by
          have := mem_border.mp (mem_inter.mp heBr).2
          simp [h1r, j.rf] at this
          exact this
        exact ((mem_sdiff.mp (mem_sdiff.mp h2R).1).2 h2B).elim
      · by_cases h1B : (g e).1 ∈ B
        · exact (j.gap _ h2A _ h1B (Touch.ends e (hl e)).symm).elim
        have h1z : (g e).1 = z := by
          by_contra hnz
          exact h1R (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1Q, h1B⟩, by simp [hnz]⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨h1z ▸ star_left hl e,
          mem_border.mpr (by
            have hzA : z ∉ A := fun hzA => disjoint_left.mp j.nq hzA hzL
            simp [h1z, h2A, hzA])⟩)
      · rw [hK] at h1K
        rcases mem_insert.mp h1K with h1v | h1w
        · exact mem_union_left _ (mem_inter.mpr ⟨h1v ▸ star_left hl e,
            mem_border.mpr (by
              have hvQ : v ∉ Q := fun hvQ => disjoint_left.mp h.nq hvQ hvK
              simp [h1v, h2Q, hvQ])⟩)
        · have h1w' : (g e).1 = w := mem_singleton.mp h1w
          have heBw : e ∈ star g w ∩ border g Q := by
            exact mem_inter.mpr ⟨h1w' ▸ star_left hl e,
              mem_border.mpr (by simp [h1w', h2Q, hwQ])⟩
          rw [← hBw] at heBw
          have h2B : (g e).2 ∈ B := by
            have := mem_border.mp (mem_inter.mp heBw).2
            simp [h1w', hwB] at this
            exact this
          exact ((mem_sdiff.mp (mem_sdiff.mp h2R).1).2 h2B).elim
      · exact (h.gap _ h2Q _ h1P (Touch.ends e (hl e)).symm).elim
  have hRle : (border g R).card ≤ 4 := by
    calc
      (border g R).card ≤ ((star g v ∩ border g Q) ∪
          (star g z ∩ border g A)).card := card_le_card hborder
      _ ≤ (star g v ∩ border g Q).card + (star g z ∩ border g A).card :=
        card_union_le _ _
      _ = 4 := by rw [h.star_near_border hg h6 hn hl (mem_insert_of_mem hvK),
        j.star_near_border hg h6 hn hl (mem_insert_of_mem hzL)]
  by_cases hR : R.Nonempty
  · by_cases hR1 : R.card = 1
    · obtain ⟨t, ht⟩ := card_eq_one.mp hR1
      have hstar : star g t = border g R := by ext e; simp [ht, star, border]
      have hsimple := h6.simple hg hn
      have hsub : star g t ⊆ (star g t ∩ star g v) ∪ (star g t ∩ star g z) := by
        intro e he
        rw [hstar] at he
        rcases mem_union.mp (hborder he) with hev | hez
        · exact mem_union_left _ (mem_inter.mpr ⟨by rwa [hstar], (mem_inter.mp hev).1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨by rwa [hstar], (mem_inter.mp hez).1⟩)
      have htv : t ≠ v := by
        intro htv
        have htR : t ∈ R := by simp [ht]
        have htQ := (mem_sdiff.mp (mem_sdiff.mp htR).1).1
        exact disjoint_left.mp h.nq htQ (htv ▸ hvK)
      have htz : t ≠ z := by
        intro htz
        have htR : t ∈ R := by simp [ht]
        exact (mem_sdiff.mp htR).2 (by simp [htz])
      have hc : (star g t).card ≤ 2 := calc
        _ ≤ ((star g t ∩ star g v) ∪ (star g t ∩ star g z)).card := card_le_card hsub
        _ ≤ (star g t ∩ star g v).card + (star g t ∩ star g z).card := card_union_le _ _
        _ ≤ 2 := by have := hsimple t v htv; have := hsimple t z htz; omega
      rw [hg.degree t] at hc
      omega
    · have hR2 : 2 ≤ R.card := by have := card_pos.mpr hR; omega
      have hcomp : 2 ≤ Rᶜ.card := by
        have hKsub : K ⊆ Rᶜ := by
          intro k hk
          simp only [mem_compl]
          intro hkR
          exact disjoint_left.mp h.nq (mem_sdiff.mp (mem_sdiff.mp hkR).1).1 hk
        calc 2 = K.card := h.size.symm
          _ ≤ Rᶜ.card := card_le_card hKsub
      have h6R := h6 R hR2 hcomp
      rw [← card_border_boundary] at h6R
      omega
  · have hRQ : Q ⊆ B ∪ {z} := by
      intro q hq
      by_cases hqB : q ∈ B
      · exact mem_union_left _ hqB
      have hqz : q = z := by
        by_contra hnz
        exact hR ⟨q, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq, hqB⟩, by simp [hnz]⟩⟩
      exact mem_union_right _ (by simp [hqz])
    have hsub : star g v ∩ border g Q ⊆ star g v ∩ star g z := by
      intro e he
      obtain ⟨hev, heQ⟩ := mem_inter.mp he
      refine mem_inter.mpr ⟨hev, ?_⟩
      have hends : (g e).1 = v ∨ (g e).2 = v := by
        have hs := hev
        simp only [star, mem_filter, mem_univ, true_and] at hs
        by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;> simp_all
      rcases hends with h1 | h2
      · have hoQ : (g e).2 ∈ Q := by
          have hvQ : v ∉ Q := fun hvQ => disjoint_left.mp h.nq hvQ hvK
          have := mem_border.mp heQ
          simp [h1, hvQ] at this
          exact this
        rcases mem_union.mp (hRQ hoQ) with hB | hz
        · have ht : Touch g v (g e).2 := by simpa [h1] using Touch.ends e (hl e)
          exact (j.gap _ (hPA (mem_insert_self _ _)) _ hB ht).elim
        · simpa [mem_singleton.mp hz] using star_right hl e
      · have hoQ : (g e).1 ∈ Q := by
          have hvQ : v ∉ Q := fun hvQ => disjoint_left.mp h.nq hvQ hvK
          have := mem_border.mp heQ
          simp [h2, hvQ] at this
          exact this
        rcases mem_union.mp (hRQ hoQ) with hB | hz
        · have ht : Touch g v (g e).1 := by simpa [h2] using (Touch.ends e (hl e)).symm
          exact (j.gap _ (hPA (mem_insert_self _ _)) _ hB ht).elim
        · simpa [mem_singleton.mp hz] using star_left hl e
    have hc := (card_le_card hsub).trans (h6.simple hg hn v z hvz)
    rw [h.star_near_border hg h6 hn hl (mem_insert_of_mem hvK)] at hc
    omega

theorem GateCut.pairs_disjoint (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hne : K ≠ L) :
    Disjoint K L := by
  apply Classical.byContradiction
  intro hnd
  obtain ⟨w, hwK, hwL⟩ := not_disjoint_iff.mp hnd
  have hKcard : (K.erase w).card = 1 := by
    rw [card_erase_of_mem hwK, h.size]
  have hLcard : (L.erase w).card = 1 := by
    rw [card_erase_of_mem hwL, j.size]
  obtain ⟨v, hvErase⟩ := card_eq_one.mp hKcard
  obtain ⟨z, hzErase⟩ := card_eq_one.mp hLcard
  have hKrep : K = {v, w} := by
    rw [← insert_erase hwK, hvErase]
    simp [pair_comm]
  have hLrep : L = {z, w} := by
    rw [← insert_erase hwL, hzErase]
    simp [pair_comm]
  have hvw : v ≠ w := by
    intro hvw
    have : (K.erase w).card = 0 := by simp [hKrep, hvw]
    omega
  have hzw : z ≠ w := by
    intro hzw
    have : (L.erase w).card = 0 := by simp [hLrep, hzw]
    omega
  have hvz : v ≠ z := by
    intro hvz
    subst z
    exact hne (by rw [hKrep, hLrep])
  have hvK : v ∈ K := by simp [hKrep]
  have hzL : z ∈ L := by simp [hLrep]
  have hzK : z ∉ K := by simp [hKrep, hvz.symm, hzw]
  have hzr : z ≠ r := fun hzr => j.rk (hzr ▸ hzL)
  have prove_side
      {Q' P' : Finset V} (hh : GateCut g r Q' K P') (hzQ : z ∈ Q') : False := by
    have hdisj : Disjoint (insert v P') (insert r L) := by
      rw [disjoint_left]
      intro a ha hcore
      rcases mem_insert.mp ha with hav | haP
      · subst a
        rcases mem_insert.mp hcore with hvr | hvL
        · exact hh.rk (hvr ▸ hvK)
        rw [hLrep] at hvL
        simp [hvz, hvw] at hvL
      · rcases mem_insert.mp hcore with har | haL
        · exact hh.rf (har ▸ haP)
        rw [hLrep] at haL
        rcases mem_insert.mp haL with haz | haw
        · exact disjoint_left.mp hh.nf hzQ (haz ▸ haP)
        · exact disjoint_left.mp hh.fq haP (mem_singleton.mp haw ▸ hwK)
    have hside := j.connected_side hl
      (hh.insert_far_joins hg h6 hn hl (mem_insert_of_mem hvK)) (by simp) hdisj
    rcases hside with hA | hB
    · exact overlapping_pairs_oriented hh j hg h6 hn hl hKrep hLrep hvz hA
    · exact overlapping_pairs_oriented hh j.flip hg h6 hn hl hKrep hLrep hvz hB
  rcases h.cover z with hzr' | hzQ | hzK' | hzP
  · exact (hzr hzr').elim
  · exact prove_side h hzQ
  · exact (hzK hzK').elim
  · exact prove_side h.flip hzP

theorem GateCut.nested_of_pair_side
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hne : K ≠ L)
    {x y : V} (hyQ : y ∈ Q) (hyA : y ∈ A) (hxP : x ∈ P) (hxB : x ∈ B)
    (hside : L ⊆ Q ∨ L ⊆ P) :
    (Q ∪ K ⊆ A ∧ B ∪ L ⊆ P) ∨
      (A ∪ L ⊆ Q ∧ P ∪ K ⊆ B) := by
  have hKL := h.pairs_disjoint j hg h6 hn hl hne
  rcases hside with hLQ | hLP
  · right
    have hPcore : Disjoint P (insert r L) := by
      rw [disjoint_left]
      intro v hvP hv
      rcases mem_insert.mp hv with hvr | hvL
      · exact h.rf (hvr ▸ hvP)
      · exact disjoint_left.mp h.nf (hLQ hvL) hvP
    have hPsub : P ⊆ B := by
      have hs := j.connected_side hl (h.far_joins hg h6 hn hl) h.far hPcore
      exact hs.resolve_left fun hPA => disjoint_left.mp j.nf (hPA hxP) hxB
    have hKsub : K ⊆ B := by
      intro v hvK
      have hdisj : Disjoint (insert v P) (insert r L) := by
        rw [disjoint_left]
        intro a ha hac
        rcases mem_insert.mp ha with hav | haP
        · subst a
          rcases mem_insert.mp hac with hvr | hvL
          · exact h.rk (hvr ▸ hvK)
          · exact disjoint_left.mp hKL hvK hvL
        · exact disjoint_left.mp hPcore haP hac
      have hs := j.connected_side hl
        (h.insert_far_joins hg h6 hn hl (mem_insert_of_mem hvK)) (by simp) hdisj
      exact (hs.resolve_left fun hA => disjoint_left.mp j.nf (hA (mem_insert_of_mem hxP)) hxB)
        (mem_insert_self _ _)
    have hPKB : P ∪ K ⊆ B := by
      exact union_subset hPsub hKsub
    refine ⟨?_, hPKB⟩
    intro v hv
    rcases mem_union.mp hv with hvA | hvL
    · rcases h.cover v with hvr | hvQ | hvK | hvP
      · exact (j.rn (hvr ▸ hvA)).elim
      · exact hvQ
      · exact (disjoint_left.mp j.nf hvA (hPKB (mem_union_right _ hvK))).elim
      · exact (disjoint_left.mp j.nf hvA (hPKB (mem_union_left _ hvP))).elim
    · exact hLQ hvL
  · left
    have hQcore : Disjoint Q (insert r L) := by
      rw [disjoint_left]
      intro v hvQ hv
      rcases mem_insert.mp hv with hvr | hvL
      · exact h.rn (hvr ▸ hvQ)
      · exact disjoint_left.mp h.nf hvQ (hLP hvL)
    have hQsub : Q ⊆ A := by
      have hs := j.connected_side hl (h.near_joins hg h6 hn hl) h.near hQcore
      exact hs.resolve_right fun hQB => disjoint_left.mp j.nf hyA (hQB hyQ)
    have hKsub : K ⊆ A := by
      intro v hvK
      have hdisj : Disjoint (insert v Q) (insert r L) := by
        rw [disjoint_left]
        intro a ha hac
        rcases mem_insert.mp ha with hav | haQ
        · subst a
          rcases mem_insert.mp hac with hvr | hvL
          · exact h.rk (hvr ▸ hvK)
          · exact disjoint_left.mp hKL hvK hvL
        · exact disjoint_left.mp hQcore haQ hac
      have hs := j.connected_side hl
        (h.insert_near_joins hg h6 hn hl (mem_insert_of_mem hvK)) (by simp) hdisj
      exact (hs.resolve_right fun hB => disjoint_left.mp j.nf hyA
        (hB (mem_insert_of_mem hyQ))) (mem_insert_self _ _)
    have hQKA : Q ∪ K ⊆ A := by
      exact union_subset hQsub hKsub
    refine ⟨hQKA, ?_⟩
    intro v hv
    rcases mem_union.mp hv with hvB | hvL
    · rcases h.cover v with hvr | hvQ | hvK | hvP
      · exact (j.rf (hvr ▸ hvB)).elim
      · exact (disjoint_left.mp j.nf (hQKA (mem_union_left _ hvQ)) hvB).elim
      · exact (disjoint_left.mp j.nf (hQKA (mem_union_right _ hvK)) hvB).elim
      · exact hvP
    · exact hLP hvL

omit [Fintype V] in
private theorem cross_cell_neighbor
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hKL : Disjoint K L) {u w : V} (hu : u ∈ Q ∩ A) (ht : Touch g u w) :
    w = r ∨ w ∈ Q ∩ A ∨ w ∈ L ∩ Q ∨ w ∈ K ∩ A := by
  obtain ⟨huQ, huA⟩ := mem_inter.mp hu
  rcases h.cover w with hwr | hwQ | hwK | hwP
  · exact Or.inl hwr
  · rcases j.cover w with hwr | hwA | hwL | hwB
    · exact Or.inl hwr
    · exact Or.inr (Or.inl (mem_inter.mpr ⟨hwQ, hwA⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_inter.mpr ⟨hwL, hwQ⟩)))
    · exact (j.gap _ huA _ hwB ht).elim
  · rcases j.cover w with hwr | hwA | hwL | hwB
    · exact Or.inl hwr
    · exact Or.inr (Or.inr (Or.inr (mem_inter.mpr ⟨hwK, hwA⟩)))
    · exact (disjoint_left.mp hKL hwK hwL).elim
    · exact (j.gap _ huA _ hwB ht).elim
  · exact (h.gap _ huQ _ hwP ht).elim

private theorem cross_cell_gate
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hKL : Disjoint K L) {a b k x y : V}
    (hL : L = {a, b}) (haQ : a ∈ Q) (hbP : b ∈ P) (hkK : k ∈ K)
    (hKA : K ∩ A ⊆ {k}) (hyQ : y ∈ Q) (hyA : y ∈ A)
    (hxP : x ∈ P) :
    GateCut g r (Q ∩ A) {a, k} ((insert r ((Q ∩ A) ∪ {a, k}))ᶜ) := by
  let C := Q ∩ A
  let S : Finset V := {a, k}
  let D := (insert r (C ∪ S))ᶜ
  have haL : a ∈ L := by simp [hL]
  have hbL : b ∈ L := by simp [hL]
  have hak : a ≠ k := by
    intro hak
    exact disjoint_left.mp hKL hkK (hak.symm ▸ haL)
  have haA : a ∉ A := fun haA => disjoint_left.mp j.nq haA haL
  have hkQ : k ∉ Q := fun hkQ => disjoint_left.mp h.nq hkQ hkK
  have hxr : x ≠ r := fun hxr => h.rf (hxr.symm ▸ hxP)
  have hxC : x ∉ C := fun hxC => disjoint_left.mp h.nf (mem_inter.mp hxC).1 hxP
  have hxa : x ≠ a := fun hxa => disjoint_left.mp h.nf haQ (hxa.symm ▸ hxP)
  have hxk : x ≠ k := fun hxk => disjoint_left.mp h.fq hxP (hxk ▸ hkK)
  change GateCut g r C S D
  refine ⟨by simp [S, card_pair hak], ⟨y, mem_inter.mpr ⟨hyQ, hyA⟩⟩,
    ⟨x, by simp [D, hxr, hxC, hxa, hxk, S]⟩, ?_, ?_, by simp [D], ?_, ?_, ?_, ?_, ?_⟩
  · simp [C, h.rn]
  · simp only [S, mem_insert, mem_singleton, not_or]
    constructor
    · intro hra
      exact j.rk (by simpa [hra] using haL)
    · intro hrk
      exact h.rk (by simpa [hrk] using hkK)
  · rw [disjoint_left]
    intro v hvC hvS
    rcases mem_insert.mp hvS with hva | hvk
    · exact haA (hva ▸ (mem_inter.mp hvC).2)
    · exact hkQ (mem_singleton.mp hvk ▸ (mem_inter.mp hvC).1)
  · rw [disjoint_left]
    intro v hvD hvS
    exact (mem_compl.mp hvD) (mem_insert_of_mem (mem_union_right _ hvS))
  · rw [disjoint_left]
    intro v hvC hvD
    exact (mem_compl.mp hvD) (mem_insert_of_mem (mem_union_left _ hvC))
  · intro v
    by_cases hvr : v = r
    · exact Or.inl hvr
    by_cases hvC : v ∈ C
    · exact Or.inr (Or.inl hvC)
    by_cases hvS : v ∈ S
    · exact Or.inr (Or.inr (Or.inl hvS))
    · exact Or.inr (Or.inr (Or.inr (by simp [D, hvr, hvC, hvS])))
  · intro u hu w hw ht
    have hn := cross_cell_neighbor h j hKL hu ht
    rcases hn with hwr | hwC | hwLQ | hwKA
    · exact (mem_compl.mp hw) (mem_insert.mpr (Or.inl hwr))
    · exact (mem_compl.mp hw) (mem_insert_of_mem (mem_union_left _ hwC))
    · rw [hL] at hwLQ
      rcases mem_insert.mp (mem_inter.mp hwLQ).1 with hwa | hwb
      · exact (mem_compl.mp hw)
          (mem_insert_of_mem (mem_union_right _ (by simp [S, hwa])))
      · have hwb' : w = b := mem_singleton.mp hwb
        exact (disjoint_left.mp h.nf (mem_inter.mp hwLQ).2 (hwb' ▸ hbP)).elim
    · have hwk : w = k := mem_singleton.mp (hKA hwKA)
      exact (mem_compl.mp hw)
        (mem_insert_of_mem (mem_union_right _ (by simp [S, hwk])))

private theorem cross_cell_contains_pair
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hKL : Disjoint K L)
    {a b x y : V} (hL : L = {a, b}) (haQ : a ∈ Q) (hbP : b ∈ P)
    (hyQ : y ∈ Q) (hyA : y ∈ A) (hxP : x ∈ P) :
    K ⊆ A := by
  by_contra hnot
  have hlt : (K ∩ A).card < 2 := by
    have hne : K ∩ A ≠ K := by
      intro heq
      exact hnot fun k hk => mem_inter.mp (heq ▸ hk) |>.2
    rw [← h.size]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hne⟩)
  obtain ⟨k, hkK⟩ := card_pos.mp (show 0 < K.card by rw [h.size]; decide)
  by_cases he : (K ∩ A).Nonempty
  · obtain ⟨q, hq⟩ := he
    have hqK := (mem_inter.mp hq).1
    have hsub : K ∩ A ⊆ {q} := by
      have hc : (K ∩ A).card = 1 := by
        have hpos := card_pos.mpr ⟨q, hq⟩
        omega
      obtain ⟨q', hc'⟩ := card_eq_one.mp hc
      have hqq : q = q' := by simpa [hc'] using hq
      rw [hqq]
      exact hc'.le
    have hc := cross_cell_gate h j hKL hL haQ hbP hqK hsub hyQ hyA hxP
    have hneq : ({a, q} : Finset V) ≠ K := by
      intro heq
      have haK : a ∈ K := heq ▸ (by simp : a ∈ ({a, q} : Finset V))
      exact disjoint_left.mp hKL haK (by simp [hL])
    have hd := hc.pairs_disjoint h hg h6 hn hl hneq
    exact disjoint_left.mp hd (by simp) hqK
  · have hc := cross_cell_gate h j hKL hL haQ hbP hkK
      (by simp [not_nonempty_iff_eq_empty.mp he]) hyQ hyA hxP
    have hneq : ({a, k} : Finset V) ≠ K := by
      intro heq
      have haK : a ∈ K := heq ▸ (by simp : a ∈ ({a, k} : Finset V))
      exact disjoint_left.mp hKL haK (by simp [hL])
    have hd := hc.pairs_disjoint h hg h6 hn hl hneq
    exact disjoint_left.mp hd (by simp) hkK

theorem GateCut.pair_on_side
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hne : K ≠ L)
    {x y : V} (hyQ : y ∈ Q) (hyA : y ∈ A) (hxP : x ∈ P) (hxB : x ∈ B) :
    L ⊆ Q ∨ L ⊆ P := by
  apply Classical.byContradiction
  intro hnot
  have hnot' : ¬ L ⊆ Q ∧ ¬ L ⊆ P := not_or.mp hnot
  obtain ⟨a, haL, haP⟩ := not_subset.mp hnot'.2
  obtain ⟨b, hbL, hbQ⟩ := not_subset.mp hnot'.1
  have hKL := h.pairs_disjoint j hg h6 hn hl hne
  have haK : a ∉ K := fun haK => disjoint_left.mp hKL haK haL
  have hbK : b ∉ K := fun hbK => disjoint_left.mp hKL hbK hbL
  have haQ : a ∈ Q := by
    rcases h.cover a with har | haQ | haK' | haP'
    · exact (j.rk (har ▸ haL)).elim
    · exact haQ
    · exact (haK haK').elim
    · exact (haP haP').elim
  have hbP : b ∈ P := by
    rcases h.cover b with hbr | hbQ' | hbK' | hbP
    · exact (j.rk (hbr ▸ hbL)).elim
    · exact (hbQ hbQ').elim
    · exact (hbK hbK').elim
    · exact hbP
  have hab : a ≠ b := fun hab => disjoint_left.mp h.nf haQ (hab ▸ hbP)
  have hpairSub : ({a, b} : Finset V) ⊆ L :=
    insert_subset haL (singleton_subset_iff.mpr hbL)
  have hL : L = {a, b} := by
    apply (eq_of_subset_of_card_le hpairSub ?_).symm
    rw [j.size, card_pair hab]
  have hKA := cross_cell_contains_pair h j hg h6 hn hl hKL hL haQ hbP hyQ hyA hxP
  have hKB := cross_cell_contains_pair h.flip j.flip hg h6 hn hl hKL
    (by simpa [pair_comm] using hL) hbP haQ hxP hxB hyQ
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < K.card by rw [h.size]; decide)
  exact disjoint_left.mp j.nf (hKA hk) (hKB hk)

theorem GateCut.chain
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {x y : V} (hyQ : y ∈ Q) (hyA : y ∈ A) (hxP : x ∈ P) (hxB : x ∈ B) :
    (Q = A ∧ K = L ∧ P = B) ∨
      (Q ∪ K ⊆ A ∧ B ∪ L ⊆ P) ∨
      (A ∪ L ⊆ Q ∧ P ∪ K ⊆ B) := by
  by_cases hKL : K = L
  · exact Or.inl (h.eq_of_pair_eq j hg h6 hn hl hKL hyQ hyA)
  · exact Or.inr (h.nested_of_pair_side j hg h6 hn hl hKL hyQ hyA hxP hxB
      (h.pair_on_side j hg h6 hn hl hKL hyQ hyA hxP hxB))

theorem GateCut.contact_same_side
    (h : GateCut g r Q K P) (j : GateCut g r A L B)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {s t x : V} (htQ : t ∈ Q) (htA : t ∈ A) (hsP : s ∈ P) (hsB : s ∈ B)
    (hx : Touch g x r) :
    x ∈ P ↔ x ∈ B := by
  exact h.contact_same_side_of_chain j hg h6 hn hl
    (h.chain j hg h6 hn hl htQ htA hsP hsB) hx

end RailBridge.Paired
