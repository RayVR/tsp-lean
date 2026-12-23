import Prescribed.Rates
import Prescribed.Walks

/-!
# A walk with no odd contact

After root deletion, start the search at a neighbor of the root.
Give each edge of the first group frequency two thirds.
Each row then has degree two at that neighbor.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x : V}

/-- With no odd contact, the first search group has three edges of frequency two thirds. -/
theorem empty_terminal_atoms (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hx : Touch g r x) :
    ∃ q : ℕ, 0 < q ∧ ∃ X F : Fin (3 * q) → Finset E,
      (∀ i, Disjoint (X i ∪ F i) (star g r)) ∧
      (∀ i, EvenState g (X i)) ∧
      (∀ i, Joins g (X i ∪ F i) (univ.erase r)) ∧
      ((∑ i, ((X i).card + 2 * (F i).card)) ≤
        q * (2 * (univ \ star g r).card + 2)) ∧
      ∀ v ≠ r, (∑ i,
        let k := (X i ∩ star g v).card
        if k = 2 then (0 : ℕ) else if k = 4 then 2 else 3) ≤ 3 * q := by
  let U : Finset V := (univ.erase r).erase x
  have hxu : insert x U = univ.erase r := by
    ext v
    simp [U, hx.1, hx.1.symm]
  have hjU : Joins g univ U :=
    hg.joins_pair hx.1.symm (by simpa [inter_comm] using hx.2)
  let R : Finset E := star g x \ star g r
  have hRcard : R.card = 3 := hx.residual_three hg h6 hn
  have hcut : inside g (insert x U) \ inside g U = R := by
    ext e
    by_cases h1x : (g e).1 = x <;> by_cases h2x : (g e).2 = x <;>
      by_cases h1r : (g e).1 = r <;> by_cases h2r : (g e).2 = r <;>
      first
      | exact (hl e (h1x.trans h2x.symm)).elim
      | simp [mem_inside, R, U, star, h1x, h2x, h1r, h2r, hx.1, hx.1.symm]
  obtain ⟨e, heR⟩ := card_pos.mp (show 0 < R.card by omega)
  have heCut : e ∈ inside g (insert x U) \ inside g U := hcut.symm ▸ heR
  obtain ⟨z, hzU, hez⟩ := next_vertex (mem_sdiff.mp heCut).1
    (mem_sdiff.mp heCut).2 (hl e)
  obtain ⟨K, hK⟩ := search_groups hl (not_mem_erase z U)
    (by rwa [insert_erase hzU])
  let a : SearchGroup V E := ⟨x, e, R⟩
  let L : Finset (SearchGroup V E) := insert a K
  have h : SearchGroups g x U L := by
    have ha := add_search_first hl (not_mem_erase x (univ.erase r)) hzU hez hK
    change SearchGroups g x U L
    simpa only [L, a, U, hcut] using ha
  have haL : a ∈ L := mem_insert_self _ _
  have haEdges : a.edges = R := rfl
  obtain ⟨B₀, hB₀⟩ := h.low
  let B : Finset E := B₀ ∩ L.biUnion SearchGroup.edges
  have hB : LowEdges L B := by
    intro c hc
    have hsub := subset_biUnion_of_mem SearchGroup.edges hc
    have heq : B ∩ c.edges = B₀ ∩ c.edges := by
      ext d
      simp only [B, mem_inter]
      tauto
    exact ⟨fun hd => (hB₀ c hc).1 (mem_inter.mp hd).1, by rw [heq, (hB₀ c hc).2]⟩
  have hBsub : B ⊆ L.biUnion SearchGroup.edges := inter_subset_right
  let D : Finset E := B \ R
  obtain ⟨M, hm, hp⟩ := h.pairs hg hB
  let A : Finset V := univ.filter fun v => v ≠ r ∧ ¬ Touch g r v
  obtain ⟨q, hq, X, hr, he, hb, hs⟩ := inner_counts hg hl h6 hn hm
    (show r ∉ A by simp [A]) (fun v hv => (mem_filter.mp hv).2.2) ∅ (by simp)
    (fun _ _ => by simp) (fun e => if e ∈ D then 1 else 2)
    (fun e => by by_cases heD : e ∈ D <;> simp [heD])
  have hev (i) : EvenState g (X i) := fun f => by simpa using he i f
  have hfreq : ∀ e ∉ star g r,
      (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2) := hb
  have hhigh : ∀ v, Touch g r v → v ∉ (∅ : Finset V) →
      ∃ e ∈ star g v \ star g r, e ∉ D := by
    intro v ht _
    by_cases hvx : v = x
    · subst v
      exact ⟨e, heR, fun heD => (mem_sdiff.mp heD).2 heR⟩
    have hvr : v ≠ r := ht.1.symm
    have hvU : v ∈ U := by simp [U, hvr, hvx]
    obtain ⟨c, hc, _, hlink⟩ := h.parent v hvU
    have hlinkEdge := (h.incident c hc).1
    have hlinkInside := h.sub hc hlinkEdge
    have hlinkRoot : c.link ∉ star g r := by
      have hend := mem_inside.mp hlinkInside
      rw [hxu] at hend
      have h1r := (mem_erase.mp hend.1).1
      have h2r := (mem_erase.mp hend.2).1
      intro hs
      exact (CycleMidpoint.star_iff hl).mp hs |>.elim h1r h2r
    have hlinkB : c.link ∉ B := (hB c hc).1
    exact ⟨c.link, mem_sdiff.mpr ⟨hlink, hlinkRoot⟩,
      fun hlinkD => hlinkB (mem_sdiff.mp hlinkD).1⟩
  have hfee := contact_fee_bound hg h6 hn (∅ : Finset V) (by simp) hm hr
    (fun i v => by
      have hnotodd := Nat.not_odd_iff_even.mpr (CycleMidpoint.degree_even (hev i) v)
      simpa using hnotodd) hfreq
    (fun v hvr hnt => hs v (mem_filter.mpr ⟨mem_univ _, hvr, hnt⟩)) hhigh
  have hXR (i) : X i ∩ star g x = X i ∩ R := by
    rw [← inter_sdiff_assoc]
    exact (sdiff_eq_self_of_disjoint ((hr i).mono_left inter_subset_left)).symm
  have hRsum : (∑ i, (X i ∩ R).card) = 6 * q := by
    rw [sum_inter_counts]
    calc
      _ = ∑ _e ∈ R, 2 * q := by
        apply sum_congr rfl
        intro d hdR
        rw [hb d (mem_sdiff.mp hdR).2, if_neg]
        · omega
        exact fun hdD => (mem_sdiff.mp hdD).2 hdR
      _ = 6 * q := by rw [sum_const, hRcard, smul_eq_mul]; omega
  have hfirst (i) : (X i ∩ R).Nonempty := by
    have hle (j) (_ : j ∈ univ) : (X j ∩ R).card ≤ 2 := by
      have heven := CycleMidpoint.degree_even (hev j) x
      have hcard : (X j ∩ R).card ≤ 3 :=
        (card_le_card inter_subset_right).trans_eq hRcard
      rw [← hXR j] at hcard ⊢
      obtain ⟨k, hk⟩ := heven
      omega
    apply card_pos.mp
    apply Classical.byContradiction
    intro hz
    have hzero : (X i ∩ R).card = 0 := by omega
    have hlt : (∑ j, (X j ∩ R).card) < ∑ _j : Fin (3 * q), 2 :=
      sum_lt_sum hle ⟨i, mem_univ _, by rw [hzero]; omega⟩
    rw [hRsum] at hlt
    have hsum2 : (∑ _j : Fin (3 * q), 2) = 6 * q := by simp; ring
    rw [hsum2] at hlt
    exact (Nat.lt_irrefl _ hlt)
  have hcenter (c : SearchGroup V E) (hc : c ∈ L) : c.center = x ∨ c.center ∈ U := by
    have hlink := (h.incident c hc).1
    have hstar := (h.incident c hc).2 hlink
    have hins := mem_inside.mp (h.sub hc hlink)
    rcases (CycleMidpoint.star_iff hl).mp hstar with hc1 | hc2
    · rw [← hc1]
      exact mem_insert.mp hins.1
    · rw [← hc2]
      exact mem_insert.mp hins.2
  have hroot_group (c : SearchGroup V E) (hc : c ∈ L) (hcx : c.center = x) : c = a := by
    apply Classical.byContradiction
    intro hca
    have hlink := (h.incident c hc).1
    have hstar := (h.incident c hc).2 hlink
    rw [hcx] at hstar
    have hins := h.sub hc hlink
    have hnr : c.link ∉ star g r := by
      intro hsr
      have hi := mem_inside.mp hins
      rw [hxu] at hi
      rcases (CycleMidpoint.star_iff hl).mp hsr with h1 | h2
      · exact (mem_erase.mp hi.1).1 h1
      · exact (mem_erase.mp hi.2).1 h2
    have hlinkR : c.link ∈ R := mem_sdiff.mpr ⟨hstar, hnr⟩
    exact disjoint_left.mp (h.blocks hc haL hca) hlink (haEdges.symm ▸ hlinkR)
  have hgroup (i) (c : SearchGroup V E) (hc : c ∈ L) (hc2 : 2 ≤ c.edges.card) :
      (X i ∩ c.edges).Nonempty := by
    rcases hcenter c hc with hcx | hcU
    · rw [hroot_group c hc hcx, haEdges]
      exact hfirst i
    have hparent := h.parent_outside hc hcU
    obtain ⟨b, hbL, hparent⟩ := hparent
    have hcRoot : c.center ≠ r := by
      intro hcr
      rw [hcr] at hcU
      simp [U] at hcU
    by_cases htouch : Touch g r c.center
    · have hc3 : c.edges.card ≤ 2 := by
        have hcsub : c.edges ⊆ star g c.center \ star g r := by
          intro d hd
          refine mem_sdiff.mpr ⟨(h.incident c hc).2 hd, ?_⟩
          intro hdr
          have hi := mem_inside.mp (h.sub hc hd)
          rw [hxu] at hi
          rcases (CycleMidpoint.star_iff hl).mp hdr with h1 | h2
          · exact (mem_erase.mp hi.1).1 h1
          · exact (mem_erase.mp hi.2).1 h2
        have hpRoot : b.link ∉ star g r := by
          intro hdr
          have hi := mem_inside.mp (h.sub hbL (h.incident b hbL).1)
          rw [hxu] at hi
          rcases (CycleMidpoint.star_iff hl).mp hdr with h1 | h2
          · exact (mem_erase.mp hi.1).1 h1
          · exact (mem_erase.mp hi.2).1 h2
        have hpsub : insert b.link c.edges ⊆ star g c.center \ star g r :=
          insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp hparent).1, hpRoot⟩) hcsub
        have hcard := card_le_card hpsub
        rw [card_insert_of_not_mem (mem_sdiff.mp hparent).2,
          htouch.residual_three hg h6 hn] at hcard
        omega
      have hcEq : c.edges.card = 2 := by omega
      have hpRoot : b.link ∉ star g r := by
        intro hdr
        have hi := mem_inside.mp (h.sub hbL (h.incident b hbL).1)
        rw [hxu] at hi
        rcases (CycleMidpoint.star_iff hl).mp hdr with h1 | h2
        · exact (mem_erase.mp hi.1).1 h1
        · exact (mem_erase.mp hi.2).1 h2
      have hpResidual : b.link ∈ star g c.center \ star g r :=
        mem_sdiff.mpr ⟨(mem_sdiff.mp hparent).1, hpRoot⟩
      have hresidual : star g c.center \ star g r = insert b.link c.edges := by
        symm
        apply eq_of_subset_of_card_le
        · refine insert_subset hpResidual ?_
          intro d hd
          refine mem_sdiff.mpr ⟨(h.incident c hc).2 hd, ?_⟩
          intro hdr
          have hi := mem_inside.mp (h.sub hc hd)
          rw [hxu] at hi
          rcases (CycleMidpoint.star_iff hl).mp hdr with h1 | h2
          · exact (mem_erase.mp hi.1).1 h1
          · exact (mem_erase.mp hi.2).1 h2
        rw [card_insert_of_not_mem (mem_sdiff.mp hparent).2, hcEq,
          htouch.residual_three hg h6 hn]
      have hparity (j) : Odd (X j ∩ star g c.center).card ↔ c.center = r := by
        have hnodd := Nat.not_odd_iff_even.mpr (CycleMidpoint.degree_even (hev j) c.center)
        simp [hcRoot, hnodd]
      have hintersection (j) : X j ∩ star g c.center = X j ∩ insert b.link c.edges := by
        rw [← hresidual, ← inter_sdiff_assoc]
        exact (sdiff_eq_self_of_disjoint ((hr j).mono_left inter_subset_left)).symm
      have hpHigh : b.link ∉ D := fun hdD => (hB b hbL).1 (mem_sdiff.mp hdD).1
      have hpCount : (∑ j, if b.link ∈ X j then 1 else 0) =
          q * (if c.center = r then 1 else 2) := by
        rw [hb b.link hpRoot, if_neg hpHigh, if_neg hcRoot]
      have hodd := third_contact_bit (X := X) (v := c.center) (y := r)
        (mem_sdiff.mp hparent).2 hintersection hparity hpCount
      refine pair_hit (D := X) hcEq (fun d hd => ?_) hodd i
      have hdB : d ∉ B := by
        have hzero := (hB c hc).2
        rw [hcEq, if_neg (by decide)] at hzero
        exact fun hdB => (card_pos.mpr ⟨d, mem_inter.mpr ⟨hdB, hd⟩⟩).ne' hzero
      rw [hb d]
      · simp [D, hdB]
      intro hdr
      have hi := mem_inside.mp (h.sub hc hd)
      rw [hxu] at hi
      rcases (CycleMidpoint.star_iff hl).mp hdr with h1 | h2
      · exact (mem_erase.mp hi.1).1 h1
      · exact (mem_erase.mp hi.2).1 h2
    · obtain ⟨hpair, heq⟩ := hp c hc (Or.inl hcU) hc2
      exact h.marked_hit hg hc hc2 hcRoot htouch hm
        ⟨fun ⦃_⦄ hd => mem_sdiff.mpr ⟨(mem_sdiff.mp (hpair hd)).1,
          fun hD => (mem_sdiff.mp (hpair hd)).2 (mem_sdiff.mp hD).1⟩,heq⟩
        hfreq (hs _ (mem_filter.mpr ⟨mem_univ _,hcRoot,htouch⟩)) i
        (CycleMidpoint.degree_even (hev i) _)
  have hinside : inside g (univ.erase r) = univ \ star g r := by
    ext d
    simp only [mem_inside, mem_erase, mem_univ, true_and, mem_sdiff,
      CycleMidpoint.star_iff hl]
    tauto
  have hcover : L.biUnion SearchGroup.edges = univ \ star g r := by
    rw [h.cover, hxu, hinside]
  have hgroupSize (c : SearchGroup V E) (hc : c ∈ L) :
      1 ≤ c.edges.card ∧ c.edges.card ≤ 3 := by
    have hpos : 1 ≤ c.edges.card := card_pos.mpr ⟨c.link, (h.incident c hc).1⟩
    rcases hcenter c hc with hcx | hcU
    · rw [hroot_group c hc hcx, haEdges, hRcard]
      omega
    obtain ⟨b, hbL, hp⟩ := h.parent_outside hc hcU
    have hsub : insert b.link c.edges ⊆ star g c.center :=
      insert_subset (mem_sdiff.mp hp).1 (h.incident c hc).2
    have hcard := card_le_card hsub
    rw [card_insert_of_not_mem (mem_sdiff.mp hp).2, hg.degree] at hcard
    exact ⟨hpos, by omega⟩
  have hsumEdges : (∑ c ∈ L, c.edges.card) = (univ \ star g r).card := by
    rw [← card_biUnion h.blocks, hcover]
  have htwice : (univ \ star g r).card = 2 * L.card := by
    have hstar := card_sdiff_add_card_eq_card (subset_univ (star g r))
    rw [hg.degree, card_univ, Turns.four_count hg hl] at hstar
    have hrCard := card_erase_add_one (mem_univ r)
    have hxCard := card_erase_add_one
      (show x ∈ univ.erase r by simp [hx.1.symm])
    rw [card_univ] at hrCard
    change U.card + 1 = (univ.erase r).card at hxCard
    rw [h.size]
    omega
  have hrel : (∑ c ∈ L, if c.edges.card = 1 then 1 else 0) =
      ∑ c ∈ L, if 3 ≤ c.edges.card then 1 else 0 := by
    have heq : (∑ c ∈ L,
        (c.edges.card + if c.edges.card = 1 then 1 else 0)) =
        ∑ c ∈ L, (2 + if 3 ≤ c.edges.card then 1 else 0) := by
      apply sum_congr rfl
      intro c hc
      have hcSize := hgroupSize c hc
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, hsumEdges, htwice,
      sum_const, smul_eq_mul] at heq
    omega
  have hBcard : B.card = 2 * (singles L).card := by
    have hlow := h.count_low hB
    rw [inter_eq_left.mpr hBsub] at hlow
    calc
      B.card = ∑ c ∈ L, if 3 ≤ c.edges.card then 2 else 0 := hlow
      _ = 2 * (∑ c ∈ L, if 3 ≤ c.edges.card then 1 else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro c _
        split <;> simp_all
      _ = 2 * (singles L).card := by rw [← hrel, ← h.count_singles]
  have hBR : (B ∩ R).card = 2 := by
    have heq : B ∩ R = B ∩ a.edges := by rw [haEdges]
    rw [heq, (hB a haL).2, if_pos]
    rw [haEdges, hRcard]
  have hDcard : D.card + 2 = 2 * (singles L).card := by
    have hc := card_sdiff_add_card_inter B R
    change (B \ R).card + 2 = 2 * (singles L).card
    rw [hBR, hBcard] at hc
    omega
  have hDsub : D ⊆ univ \ star g r := by
    rw [← hcover]
    exact (sdiff_subset.trans hBsub)
  let F : Fin (3 * q) → Finset E := fun i => singles L \ X i
  have hsingleRoot : Disjoint (singles L) (star g r) := by
    rw [disjoint_left]
    intro d hdS hdR
    have hdC := singles_subset L hdS
    rw [hcover] at hdC
    exact (mem_sdiff.mp hdC).2 hdR
  have hdisjoint (i) : Disjoint (X i ∪ F i) (star g r) :=
    disjoint_union_left.mpr ⟨hr i, hsingleRoot.mono_left sdiff_subset⟩
  have hjoins (i) : Joins g (X i ∪ F i) (univ.erase r) := by
    intro u hu v hv f hf
    have hrepair := h.after_repair (hgroup i) f
      (fun d hd => by
        have hdr := disjoint_left.mp (hdisjoint i) hd
        have hend := not_or.mp (mt (CycleMidpoint.star_iff hl).mpr hdr)
        exact hf d (mem_inter.mpr ⟨hd, mem_inside.mpr
          ⟨mem_erase.mpr ⟨hend.1, mem_univ _⟩,
            mem_erase.mpr ⟨hend.2, mem_univ _⟩⟩⟩))
    have same (w : V) (hw : w ∈ univ.erase r) : f x = f w := by
      by_cases hwx : w = x
      · rw [hwx]
      exact hrepair w (by simp [U, (mem_erase.mp hw).1, hwx])
    exact (same u hu).symm.trans (same v hv)
  have hsr : Disjoint (singles L ∪ D) (star g r) := disjoint_union_left.mpr
    ⟨hsingleRoot, disjoint_left.mpr fun _ he => (mem_sdiff.mp (hDsub he)).2⟩
  have hc := interior_price (hB.disjoint.mono_right sdiff_subset) hsr hr hfreq (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hcount : (D.card : ℝ) + 2 = 2 * (singles L).card := by exact_mod_cast hDcard
  have hlength : (∑ i, ((X i).card + 2 * (F i).card)) ≤
      q * (2 * (univ \ star g r).card + 2) := by
    apply le_of_eq
    apply Nat.cast_injective (R := ℝ)
    unfold F
    push_cast
    rw [hc]
    linarith only [congrArg (fun a : ℝ => (q : ℝ) * a) hcount]
  refine ⟨q, hq, X, F, hdisjoint, hev, hjoins, hlength, ?_⟩
  intro v hvr
  simpa using hfee v hvr

#print axioms empty_terminal_atoms

end
end RailBridge.Paired
