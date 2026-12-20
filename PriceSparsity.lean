import SpanAverage
import FreeMaximum

/-!
# A density bound at a price maximum

Use three disjoint sets that make the same connections. Select an edge of the first set.
One of the other two sets has no edge between the same free components.
Divide that set into two subsets. Each subset misses one of the two components.
Thus the selected edge decreases the count for each subset.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {D : Finset E}

private lemma join_of_disjoint_border {A : Finset V} {e : E}
    (hX : Disjoint X (border g A)) (he : e ∈ border g A) :
    (clusters g (insert e X) univ).parts.card < (clusters g X univ).parts.card := by
  refine join_edge (mem_inside.mpr ⟨mem_univ _, mem_univ _⟩) fun hpart => ?_
  have hmem : (g e).2 ∈ (clusters g X univ).part (g e).1 := by
    rw [hpart]
    exact (clusters g X univ).mem_part (mem_univ _)
  have hrel := (mem_part.mp hmem).2.2 (fun v => decide (v ∈ A)) fun x hx => by
    have hnot : x ∉ border g A := disjoint_left.mp hX (mem_inter.mp hx).1
    have hiff : (g x).1 ∈ A ↔ (g x).2 ∈ A := not_not.mp (mem_border.not.mp hnot)
    simp [hiff]
  exact (mem_border.mp he) (by simpa using hrel)

theorem separate_ends {B : Finset E} {e : E}
    (hu : (clusters g D univ).part (g e).1 ≠ (clusters g D univ).part (g e).2)
    (hb : Disjoint B (border g ((clusters g D univ).part (g e).1) ∩
      border g ((clusters g D univ).part (g e).2))) :
    ∃ T ⊆ B, (clusters g (insert e (D ∪ T)) univ).parts.card <
        (clusters g (D ∪ T) univ).parts.card ∧
      (clusters g (insert e (D ∪ (B \ T))) univ).parts.card <
        (clusters g (D ∪ (B \ T)) univ).parts.card := by
  let P₁ := (clusters g D univ).part (g e).1
  let P₂ := (clusters g D univ).part (g e).2
  have hP₁ : P₁ ∈ (clusters g D univ).parts := (clusters g D univ).part_mem.mpr (mem_univ _)
  have hP₂ : P₂ ∈ (clusters g D univ).parts := (clusters g D univ).part_mem.mpr (mem_univ _)
  have hD : ∀ {P}, P ∈ (clusters g D univ).parts → Disjoint D (border g P) := fun hP =>
    disjoint_left.mpr fun x hxD hxB =>
      disjoint_left.mp (mem_clusters.mp hP).2.2.2 hxD
        (mem_across.mpr ⟨mem_univ _, mem_univ _, mem_border.mp hxB⟩)
  have he₁ : e ∈ border g P₁ := mem_border.mpr fun hiff =>
    hu ((clusters g D univ).part_eq_of_mem hP₁
      (hiff.mp ((clusters g D univ).mem_part (mem_univ _)))).symm
  have he₂ : e ∈ border g P₂ := mem_border.mpr fun hiff =>
    hu ((clusters g D univ).part_eq_of_mem hP₂
      (hiff.mpr ((clusters g D univ).mem_part (mem_univ _))))
  refine ⟨B ∩ border g P₁, inter_subset_left, ?_, ?_⟩
  · refine join_of_disjoint_border (disjoint_union_left.mpr ⟨hD hP₂, ?_⟩) he₂
    exact disjoint_left.mpr fun x hxT hx₂ =>
      disjoint_left.mp hb (mem_inter.mp hxT).1 (mem_inter.mpr ⟨(mem_inter.mp hxT).2, hx₂⟩)
  · refine join_of_disjoint_border (disjoint_union_left.mpr ⟨hD hP₁, ?_⟩) he₁
    exact disjoint_left.mpr fun x hxS hx₁ =>
      (mem_sdiff.mp hxS).2 (mem_inter.mpr ⟨(mem_sdiff.mp hxS).1, hx₁⟩)

#print axioms RailBridge.Uniform.separate_ends

theorem order_spans [Nonempty V] (ha : Connected g univ)
    {F : Finset E} (hf : F.Nonempty) (hd : Disjoint F D)
    (hfull : ∀ U ∈ (clusters g D univ).parts, inside g U ⊆ D)
    (hpair : ∀ U ∈ (clusters g D univ).parts, ∀ W ∈ (clusters g D univ).parts,
      U ≠ W → (border g U ∩ border g W).card ≤ 2)
    (hr : 3 * (clusters g D univ).parts.card ≤
      F.card + 3 * (clusters g (D ∪ F) univ).parts.card)
    (hm : ∀ T ⊂ F, T.card + 3 * (clusters g (D ∪ T) univ).parts.card ≤
      3 * (clusters g D univ).parts.card) :
    ∃ A B : Finset E, A ⊆ F ∧ B ⊆ F ∧ Disjoint A B ∧
      (clusters g (D ∪ A) univ).parts.card = (clusters g (D ∪ F) univ).parts.card ∧
      (clusters g (D ∪ B) univ).parts.card = (clusters g (D ∪ F) univ).parts.card ∧
      Joins g (univ \ (A ∪ B)) univ ∧
      ∃ e ∈ A, ∃ T ⊆ B, (clusters g (insert e (D ∪ T)) univ).parts.card <
        (clusters g (D ∪ T) univ).parts.card ∧
      (clusters g (insert e (D ∪ (B \ T))) univ).parts.card <
        (clusters g (D ∪ (B \ T)) univ).parts.card := by
  let m := fun S => (clusters g (D ∪ S) univ).parts.card
  have hu (e : E) (he : e ∈ F) :
      (clusters g D univ).part (g e).1 ≠ (clusters g D univ).part (g e).2 := by
    intro heq
    refine disjoint_left.mp hd he
      (hfull _ ((clusters g D univ).part_mem.mpr (mem_univ (g e).1))
        (mem_inside.mpr ⟨(clusters g D univ).mem_part (mem_univ _), ?_⟩))
    rw [heq]
    exact (clusters g D univ).mem_part (mem_univ _)
  have hconn (J K : Finset E) (hj : J ⊆ F) (h : m J = m F) (hk : K ⊆ F)
      (hdj : Disjoint K J) : Joins g (univ \ K) univ := by
    let L := univ \ K
    have hp : D ∪ L = L := union_eq_right.mpr fun e he =>
      mem_sdiff.mpr ⟨mem_univ e, fun hem => disjoint_left.mp hd (hk hem) he⟩
    have hi : J ⊆ F ∩ L := subset_inter hj fun e he =>
      mem_sdiff.mpr ⟨mem_univ e, fun heK => disjoint_left.mp hdj heK he⟩
    have he : F ∪ L = univ := by
      refine eq_univ_of_forall fun e => ?_
      by_cases hh : e ∈ K
      · exact mem_union_left _ (hk hh)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ e,hh⟩)
    have hx := parts_union ha D F L
    have hm' := clusters_mono (g := g) (U := univ) (union_subset_union (Subset.rfl : D ⊆ D) hi)
    have hc : (clusters g univ univ).parts.card = 1 := (joins_iff univ_nonempty).mp
      fun v _ u _ f ht => ha f (fun e hem => ht e (mem_inter.mpr
        ⟨hem, mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)) v u
    rw [hp,he,union_eq_right.mpr (subset_univ D),hc] at hx
    have hl := clusters_mono (g := g) (U := univ) (subset_univ L)
    change (clusters g (D ∪ J) univ).parts.card = (clusters g (D ∪ F) univ).parts.card at h
    apply (joins_iff univ_nonempty).mpr
    change (clusters g L univ).parts.card = 1
    omega
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,h₁,h₂,h₃⟩ := span_dense ha hr hm
  have hna : A.Nonempty := by
    refine Classical.byContradiction fun hem => ?_
    rw [not_nonempty_iff_eq_empty.mp hem, union_empty] at h₁
    obtain ⟨e,he⟩ := hf
    have hlo := join_edge (mem_inside.mpr ⟨mem_univ _,mem_univ _⟩) (hu e he)
    have hh := clusters_mono (g := g) (U := univ)
      (insert_subset (mem_union_right D he) (subset_union_left : D ⊆ D ∪ F))
    omega
  obtain ⟨e,he⟩ := hna
  have hne := hu e (hA he)
  let P := (clusters g D univ).part (g e).1
  let Q := (clusters g D univ).part (g e).2
  have hp := (clusters g D univ).part_mem.mpr (mem_univ (g e).1)
  have hq := (clusters g D univ).part_mem.mpr (mem_univ (g e).2)
  by_cases hb : Disjoint B (border g P ∩ border g Q)
  · exact ⟨A,B,hA,hB,hAB,h₁,h₂, hconn C _ hC h₃ (union_subset hA hB)
      (disjoint_union_left.mpr ⟨hAC,hBC⟩), e,he,separate_ends hne hb⟩
  have hc : Disjoint C (border g P ∩ border g Q) := by
    refine Classical.byContradiction fun hnc => ?_
    obtain ⟨b,hbB,hb'⟩ := not_disjoint_iff.mp hb
    obtain ⟨c,hcC,hc'⟩ := not_disjoint_iff.mp hnc
    have heb : e ≠ b := fun h => disjoint_left.mp hAB he (h.symm ▸ hbB)
    have hec : e ≠ c := fun h => disjoint_left.mp hAC he (h.symm ▸ hcC)
    have hbc : b ≠ c := fun h => disjoint_left.mp hBC hbB (h.symm ▸ hcC)
    have he' : e ∈ border g P ∩ border g Q := by
      refine mem_inter.mpr ⟨mem_border.mpr fun hh => hne ?_, mem_border.mpr fun hh => hne ?_⟩
      · exact ((clusters g D univ).part_eq_of_mem hp
          (hh.mp ((clusters g D univ).mem_part (mem_univ _)))).symm
      · exact (clusters g D univ).part_eq_of_mem hq
          (hh.mpr ((clusters g D univ).mem_part (mem_univ _)))
    have hh : ({e,b,c} : Finset E) ⊆ border g P ∩ border g Q :=
      insert_subset he' (insert_subset hb' (singleton_subset_iff.mpr hc'))
    have hh' := (card_le_card hh).trans (hpair _ hp _ hq hne)
    simp [heb, hec, hbc] at hh'
  exact ⟨A,C,hA,hC,hAC,h₁,h₃,hconn B _ hB h₂ (union_subset hA hC)
    (disjoint_union_left.mpr ⟨hAB,hBC.symm⟩),e,he,separate_ends hne hc⟩

#print axioms order_spans

/-- At a maximum, the size of a nonempty set of priced edges is less than three times its rank. -/
theorem peak_sparse [Nonempty V] {w : Finset E → ℝ}
    (hw : VoidLaw g w) (hap : ∀ S, priceExcess g w S ≤ priceExcess g w D)
    (hpair : ∀ U ∈ (clusters g D univ).parts, ∀ W ∈ (clusters g D univ).parts,
      U ≠ W → (border g U ∩ border g W).card ≤ 2)
    {Y : Finset E} (hy : Y.Nonempty) (hyd : Disjoint Y D) :
    Y.card + 3 * (clusters g (D ∪ Y) univ).parts.card <
      3 * (clusters g D univ).parts.card := by
  classical
  by_contra! h
  let L := Y.powerset.filter fun T =>
    T.Nonempty ∧ 3 * (clusters g D univ).parts.card ≤
      T.card + 3 * (clusters g (D ∪ T) univ).parts.card
  obtain ⟨F,hf,hmin⟩ := exists_min_image L card
    ⟨Y, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hy,h⟩⟩
  obtain ⟨hfY,hne,hr⟩ := mem_filter.mp hf
  have hsub := mem_powerset.mp hfY
  have hd := hyd.mono_left hsub
  have hm (T : Finset E) (ht : T ⊂ F) :
      T.card + 3 * (clusters g (D ∪ T) univ).parts.card ≤
        3 * (clusters g D univ).parts.card := by
    rcases T.eq_empty_or_nonempty with rfl|ht'
    · simp
    · by_contra! hlt
      exact not_le.mpr (card_lt_card ht) (hmin T (mem_filter.mpr
        ⟨mem_powerset.mpr (ht.1.trans hsub),ht',hlt.le⟩))
  have ha : Connected g univ := fun f h e₁ e₂ =>
    void_join hw e₁ (mem_univ _) e₂ (mem_univ _) f fun e he => h e (mem_inter.mp he).1
  obtain ⟨A,B,hA,hB,hab,h₁,h₂,hc,e,he,T,ht,he₁,he₂⟩ :=
    order_spans ha hne hd (fun _ => peak_full hap) hpair hr hm
  have hl : ∀ a ∈ A ∪ B, (g a).1 ≠ (g a).2 := by
    intro a ha' heq
    have hp := (clusters g D univ).part_mem.mpr (mem_univ (g a).1)
    have hm' := (clusters g D univ).mem_part (mem_univ (g a).1)
    exact disjoint_left.mp hd (union_subset hA hB ha')
      (peak_full hap hp (mem_inside.mpr ⟨hm', heq ▸ hm'⟩))
  have hi := span_gain ha hw hc hl hab hA hB h₁ h₂ he ht he₁ he₂
  have hcard : ((univ \ (D ∪ F)).card : ℝ) + F.card = (univ \ D).card := by
    exact_mod_cast (show (univ \ (D ∪ F)).card + F.card = (univ \ D).card by
      rw [card_sdiff (subset_univ _), card_sdiff (subset_univ D), card_union_of_disjoint hd.symm]
      have hh := card_le_card (subset_univ (D ∪ F))
      rw [card_union_of_disjoint hd.symm] at hh
      omega)
  have hreal : 3 * ((clusters g D univ).parts.card : ℝ) ≤
      F.card + 3 * ((clusters g (D ∪ F) univ).parts.card : ℝ) := by exact_mod_cast hr
  have hmax := hap (D ∪ F)
  unfold priceExcess at hmax
  simp_rw [mul_sub, sum_sub_distrib] at hmax hi
  linarith only [hmax,hi,hcard,hreal]

#print axioms peak_sparse

/-!
# Edges between partition parts

Edges between different parts of `P` are not in `D`.
Each component absent from `P.parts` remains a component after the addition of these edges.
-/

variable {U : Finset V}

theorem collapse_family (P : Finpartition U)
    (hp : P.parts ⊆ (clusters g D univ).parts) (hne : P.parts.Nonempty) :
    let F := (inside g U).filter fun e => P.part (g e).1 ≠ P.part (g e).2
    Disjoint F D ∧ (clusters g D univ).parts.card + 1 ≤
      P.parts.card + (clusters g (D ∪ F) univ).parts.card := by
  intro F
  have hnotU : ∀ B ∈ (clusters g D univ).parts \ P.parts, ∀ v ∈ U, v ∉ B := by
    intro B hB v hvU hvB
    obtain ⟨hB', hBP⟩ := mem_sdiff.mp hB
    have hPv : P.part v ∈ P.parts := P.part_mem.mpr hvU
    have hEq : B = P.part v :=
      (clusters g D univ).eq_of_mem_parts hB' (hp hPv) hvB (P.mem_part hvU)
    exact hBP (hEq ▸ hPv)
  refine ⟨?_, ?_⟩
  · rw [disjoint_left]
    intro e heF heD
    obtain ⟨heU, hneP⟩ := mem_filter.mp heF
    obtain ⟨h1U, _⟩ := mem_inside.mp heU
    have hA : P.part (g e).1 ∈ P.parts := P.part_mem.mpr h1U
    have hdisj : Disjoint D (across g univ (P.part (g e).1)) :=
      (mem_clusters.mp (hp hA)).2.2.2
    refine disjoint_left.mp hdisj heD (mem_across.mpr ⟨mem_univ _, mem_univ _, ?_⟩)
    intro hiff
    exact hneP (P.part_eq_of_mem hA (hiff.mp (P.mem_part h1U))).symm
  · set Q := (clusters g D univ).parts \ P.parts
    have hQsub : Q ⊆ (clusters g (D ∪ F) univ).parts := by
      intro B hBQ
      obtain ⟨hBne, hBsub, hBJ, hBdisj⟩ := mem_clusters.mp (mem_sdiff.mp hBQ).1
      refine mem_clusters.mpr ⟨hBne, hBsub, joins_mono hBJ subset_union_left,
        disjoint_union_left.mpr ⟨hBdisj, ?_⟩⟩
      rw [disjoint_left]
      intro e heF heA
      obtain ⟨h1U, h2U⟩ := mem_inside.mp (mem_filter.mp heF).1
      exact (mem_across.mp heA).2.2 (iff_of_false (hnotU B hBQ _ h1U) (hnotU B hBQ _ h2U))
    obtain ⟨A₀, hA₀⟩ := hne
    obtain ⟨v₀, hv₀A₀⟩ := P.nonempty_of_mem_parts hA₀
    have hv₀U : v₀ ∈ U := P.le hA₀ hv₀A₀
    set C := (clusters g (D ∪ F) univ).part v₀
    have hC : C ∈ (clusters g (D ∪ F) univ).parts :=
      (clusters g (D ∪ F) univ).part_mem.mpr (mem_univ v₀)
    have hCQ : C ∉ Q := fun h => hnotU C h v₀ hv₀U ((clusters g (D ∪ F) univ).mem_part (mem_univ v₀))
    have hcard : Q.card + 1 ≤ (clusters g (D ∪ F) univ).parts.card := by
      simpa [card_insert_of_not_mem hCQ] using card_le_card (insert_subset hC hQsub)
    have hsdiff : Q.card + P.parts.card = (clusters g D univ).parts.card :=
      card_sdiff_add_card_eq_card hp
    omega

#print axioms collapse_family

/-- The cut of the union bounds the sum of the cut sizes of the parts. -/
theorem peak_family [Nonempty V] {w : Finset E → ℝ}
    (hw : VoidLaw g w) (hap : ∀ S, priceExcess g w S ≤ priceExcess g w D)
    (hpair : ∀ A ∈ (clusters g D univ).parts, ∀ B ∈ (clusters g D univ).parts,
      A ≠ B → (border g A ∩ border g B).card ≤ 2)
    (P : Finpartition U) (hp : P.parts ⊆ (clusters g D univ).parts)
    (hn : 2 ≤ P.parts.card) :
    (∑ A ∈ P.parts, (border g A).card) + 8 ≤ (border g U).card + 6 * P.parts.card := by
  let F := (inside g U).filter fun e => P.part (g e).1 ≠ P.part (g e).2
  obtain ⟨hd,hc⟩ := collapse_family P hp (card_pos.mp (by omega))
  have he := border_sum (g := g) U P
  change (∑ A ∈ P.parts, (border g A).card) = (border g U).card + 2 * F.card at he
  by_cases h : F.Nonempty
  · have hs := peak_sparse hw hap hpair h hd
    dsimp [F] at *
    omega
  · have hh := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    omega

#print axioms peak_family

end
end RailBridge.Uniform
