import ComponentBorders
import SmallCutScores

/-!
# Components after deletion of an internal cut

A component that misses the first side and the exterior has six or more edges to the first side.
Such components use disjoint sets of deleted edges.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

def stranded (g : E → V × V) (U A : Finset V) : Finset (Finset V) :=
  (clusters g (univ \ across g U A) univ).parts.filter fun C => C ⊆ U \ A

theorem stranded_edges {C : Finset V} (hc : C ∈ stranded g U A) :
    border g C ⊆ across g U A :=
  component_border (mem_filter.mp hc).1

private theorem common_part (hj : Joins g univ A) (hd : Disjoint D (inside g A))
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (clusters g (univ \ D) univ).part x = (clusters g (univ \ D) univ).part y := by
  have he : x ∈ (clusters g (univ \ D) univ).part y := by
    refine mem_part.mpr ⟨mem_univ _, mem_univ _, ?_⟩
    intro f hf
    apply hj y hy x hx f
    intro e he
    have ha := (mem_inter.mp he).2
    exact hf e (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp hd h ha⟩,
      mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩)
  exact Finpartition.part_eq_of_mem _ ((Finpartition.part_mem _).mpr (mem_univ y)) he

theorem stranded_count (hAU : A ⊆ U) (ha : A.Nonempty) (hj : Joins g univ A)
    (ho : (univ \ U).Nonempty) (he : Joins g univ (univ \ U)) :
    (clusters g (univ \ across g U A) univ).parts.card ≤
      (stranded g U A).card + 1 + (if (border g U ∩ border g A).card = 0 then 1 else 0) := by
  let D := across g U A
  let P := clusters g (univ \ D) univ
  obtain ⟨v, hv⟩ := ha
  obtain ⟨u, hu⟩ := ho
  have hA : Disjoint D (inside g A) := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    exact (mem_across.mp h₁).2.2 (iff_of_true (mem_inside.mp h₂).1 (mem_inside.mp h₂).2)
  have hO : Disjoint D (inside g (univ \ U)) := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    exact (mem_sdiff.mp (mem_inside.mp h₂).1).2 (mem_across.mp h₁).1
  have hsub : P.parts ⊆ stranded g U A ∪ {P.part v, P.part u} := by
    intro C hc
    by_cases hn : C ⊆ U \ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hc, hn⟩)
    obtain ⟨w, hw, hs⟩ := not_subset.mp hn
    apply mem_union_right
    rw [← P.part_eq_of_mem hc hw, mem_insert, mem_singleton]
    by_cases h : w ∈ A
    · exact Or.inl (common_part hj hA h hv)
    exact Or.inr (common_part he hO
      (mem_sdiff.mpr ⟨mem_univ _, fun h' => hs (mem_sdiff.mpr ⟨h',h⟩)⟩) hu)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  change P.parts.card ≤ _
  split
  · have hcap : ({P.part v, P.part u} : Finset (Finset V)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  next h =>
    obtain ⟨e, hen⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have huv : P.part (g e).1 = P.part (g e).2 := by
      apply P.part_eq_of_mem (P.part_mem.mpr (mem_univ _))
      refine mem_part.mpr ⟨mem_univ _, mem_univ _, ?_⟩
      intro f hf
      apply Eq.symm
      apply hf e
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, by simp⟩
      exact mem_border.mp (mem_inter.mp hen).1
        (iff_of_true (mem_across.mp h).1 (mem_across.mp h).2.1)
    have mid (a b : V) (h : P.part a = P.part b) (ha : a ∈ A) (hb : b ∉ U) :
        P.part v = P.part u := by
      exact (common_part hj hA hv ha).trans (h.trans
        (common_part he hO (mem_sdiff.mpr ⟨mem_univ _, hb⟩) hu))
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hen
    have hn := mem_border.mp h₁
    have hm := mem_border.mp h₂
    have hpart : P.part v = P.part u := by
      by_cases hy : (g e).1 ∈ A
      · exact mid _ _ huv hy (fun hb => hn (iff_of_true (hAU hy) hb))
      · have hb : (g e).2 ∈ A := by tauto
        exact mid _ _ huv.symm hb (fun ha => hn (iff_of_true ha (hAU hb)))
    rw [hpart, pair_eq_singleton, card_singleton] at hcount
    omega


end
end RailBridge.Uniform

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem strands_size (hg : Wide g) (hu : U ≠ univ) :
    6 * (stranded g U A).card ≤ (across g U A).card := by
  let F := stranded g U A
  have hd : (F : Set (Finset V)).PairwiseDisjoint (border g) := by
    intro C hc C' hc' hn
    obtain ⟨hp,hs⟩ := mem_filter.mp (show C ∈ F from hc)
    obtain ⟨hp',hs'⟩ := mem_filter.mp (show C' ∈ F from hc')
    refine disjoint_left.mpr fun e he he' => ?_
    have hx := (mem_across.mp (stranded_edges hc he)).2.2
    have hy := mem_border.mp he
    have hz := mem_border.mp he'
    have hdis (v : V) (ha : v ∈ A) : v ∉ C ∧ v ∉ C' :=
      ⟨fun hv => (mem_sdiff.mp (hs hv)).2 ha, fun hv => (mem_sdiff.mp (hs' hv)).2 ha⟩
    have hne {v : V} (h : v ∈ C) (h' : v ∈ C') : False :=
      hn ((clusters g (univ \ across g U A) univ).eq_of_mem_parts hp hp' h h')
    by_cases hl : (g e).1 ∈ A
    · obtain ⟨h,h'⟩ := hdis _ hl
      exact hne (v := (g e).2) (by tauto) (by tauto)
    · obtain ⟨h,h'⟩ := hdis (g e).2 (by tauto)
      exact hne (v := (g e).1) (by tauto) (by tauto)
  calc
    _ = ∑ _C ∈ F, 6 := by simp [F, Nat.mul_comm]
    _ ≤ ∑ C ∈ F, (border g C).card := by
      apply sum_le_sum
      intro C hc
      obtain ⟨hp,hs⟩ := mem_filter.mp hc
      apply (hg C (mem_clusters.mp hp).1 ?_).1
      intro h
      exact hu (eq_univ_of_forall fun v => (mem_sdiff.mp (hs (show v ∈ C by simp [h]))).1)
    _ = (F.biUnion (border g)).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (by
      intro e he
      obtain ⟨C,hc,he⟩ := mem_biUnion.mp he
      exact stranded_edges hc he)

set_option maxHeartbeats 600000 in
/-- Move a component without exterior edges to the other side.
The decrease in each cut size equals the cut size of this component. -/
theorem move_strand {C : Finset V} (hc : C ∈ stranded g U A) :
    (border g (A ∪ C)).card + (border g C).card = (border g A).card ∧
    (border g ((U \ A) \ C)).card + (border g C).card = (border g (U \ A)).card := by
  have hs : C ⊆ U \ A := (mem_filter.mp hc).2
  have hdis : Disjoint A C :=
    disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp (hs hw)).2 hv
  have hB : border g C ⊆ border g A := fun _ he => (mem_inter.mp (stranded_edges hc he)).2
  have hD : border g C ⊆ border g (U \ A) := by
    intro e he
    have h := stranded_edges hc he
    rw [← across_flip (A := A)] at h
    exact (mem_inter.mp h).2
  have hdelta (Y Z : Finset V) (h : Disjoint Y Z) (h' : border g Z ⊆ border g Y) :
      border g (Y ∪ Z) = border g Y \ border g Z := by
    ext e
    have hd (u : V) : u ∈ Y → u ∉ Z := fun hy hz => disjoint_left.mp h hy hz
    have h1 := hd (g e).1
    have h2 := hd (g e).2
    have h3 := fun he => mem_border.mp (h' ((mem_border (e := e)).mpr he))
    clear * - h1 h2 h3
    simp only [mem_border, mem_union, mem_sdiff]
    tauto
  have hdelta' (Y : Finset V) (hs : C ⊆ Y) (hD : border g C ⊆ border g Y) :
      border g (Y \ C) = border g Y \ border g C := by
    ext e
    have h1 : (g e).1 ∈ C → (g e).1 ∈ Y := fun h => hs h
    have h2 : (g e).2 ∈ C → (g e).2 ∈ Y := fun h => hs h
    have h3 := fun he => mem_border.mp (hD ((mem_border (e := e)).mpr he))
    clear * - h1 h2 h3
    simp only [mem_border, mem_sdiff]
    tauto
  rw [hdelta _ _ hdis hB, hdelta' _ hs hD, card_sdiff hB, card_sdiff hD]
  exact ⟨Nat.sub_add_cancel (card_le_card hB), Nat.sub_add_cancel (card_le_card hD)⟩


end
end RailBridge.Uniform

/-!
# The cost of missing all edges of an internal cut

A component without exterior edges can change sides.
Each cut size then decreases by six or more.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem width_ten (j : ℕ) : width j ≤ 10 := by
  unfold width
  split <;> omega

private theorem strand_slack (hg : Wide g) (hu : U ≠ univ)
    (ha : A ⊆ U) (hn : A.Nonempty)
    (he : (border g U ∩ border g A).card < (border g U).card)
    {C : Finset V} (hc : C ∈ stranded g U A) :
    12 ≤ (border g A).card ∧ 12 ≤ (border g (U \ A)).card := by
  have proper {Y : Finset V} (hy : Y ⊆ U) : Y ≠ univ := by
    intro hyu
    exact hu (eq_univ_of_forall fun v => hy (by simp [hyu]))
  obtain ⟨hp,hs⟩ := mem_filter.mp hc
  have hns : ((U \ A) \ C).Nonempty := by
    by_contra hz
    have hBC : U \ A = C := Subset.antisymm (by_contra fun h => hz (sdiff_nonempty.mpr h)) hs
    have h0 : (border g U ∩ border g (U \ A)).card = 0 := by
      rw [hBC, card_eq_zero, eq_empty_iff_forall_not_mem]
      intro e he'
      have hi := mem_across.mp (stranded_edges hc (mem_inter.mp he').2)
      exact mem_border.mp (mem_inter.mp he').1 (iff_of_true hi.1 hi.2.1)
    rw [ports_compl ha] at h0
    omega
  have hcu : C ⊆ U := Subset.trans hs sdiff_subset
  have h1 := (hg C (mem_clusters.mp hp).1 (proper hcu)).1
  have h2 := (hg (A ∪ C) (hn.mono subset_union_left) (proper (union_subset ha hcu))).1
  have h3 := (hg _ hns (proper (Subset.trans sdiff_subset sdiff_subset))).1
  have h4 := move_strand hc
  omega

theorem deletion_loss (hg : Wide g) (hu : U ≠ univ)
    (hd : (border g U).card < width U.card)
    (hp : ∀ B : Finset V, B.Nonempty → B ⊂ U → width B.card ≤ (border g B).card)
    (ha : A ⊂ U) (hn : A.Nonempty) (hj : Joins g univ A) :
    (clusters g (univ \ across g U A) univ).parts.card +
      crossFloor U.card (border g U).card A.card (border g U ∩ border g A).card ≤
      (across g U A).card + 1 + saved (border g U).card (border g U ∩ border g A).card := by
  have hout : (univ \ U).Nonempty := sdiff_nonempty.mpr
    (fun h => hu (Subset.antisymm (subset_univ U) h))
  have ho : Joins g univ (univ \ U) := by
    apply narrow_join hg
    · obtain ⟨v,hv⟩ := hn
      intro h
      exact (mem_sdiff.mp (show v ∈ univ \ U by rw [h]; simp)).2 (ha.1 hv)
    rw [compl_border]
    exact lt_trans hd (lt_of_le_of_lt (width_ten U.card) (by decide))
  have hcount := stranded_count ha.1 hn hj hout ho
  have hsize := strands_size (A := A) hg hu
  have hcut := hp A hn ha
  have hcomp := hp (U \ A) (sdiff_nonempty.mpr ha.2) ⟨sdiff_subset, by
    obtain ⟨v,hv⟩ := hn
    exact fun h => (mem_sdiff.mp (h (ha.1 hv))).2 hv⟩
  have hA := border_decomp (g := g) ha.1
  have hB := border_decomp (g := g) (sdiff_subset : U \ A ⊆ U)
  rw [across_flip, ports_compl ha.1] at hB
  rw [card_sdiff ha.1] at hcomp
  have hle : (border g U ∩ border g A).card ≤ (border g U).card :=
    card_le_card inter_subset_left
  have w₁ := width_ten A.card
  have w₂ := width_ten (U.card - A.card)
  have hmin := (hg U (hn.mono ha.1) hu).1
  unfold crossFloor saved
  by_cases h0 : (stranded g U A).card = 0
  · split_ifs at hcount ⊢ <;> omega
  rcases hle.eq_or_lt with h | h
  · split_ifs at hcount ⊢ <;> omega
  obtain ⟨C,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  have hmove := strand_slack hg hu ha.1 hn h hc
  split_ifs at hcount ⊢ <;> omega


end
end RailBridge.Uniform
