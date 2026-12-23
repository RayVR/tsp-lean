import ManyPairs.Marks
import UniformRank.Reflection

/-!
# The reserve from all search groups

In three rows on average, a singleton group costs four copies.
Each other group costs one copy per edge and one more per edge with high frequency.
The total estimate pays for all the missing singleton edges twice.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V}

/-- The number of copies above four in three rows on average. -/
def searchExcess (g : E → V × V) (r : V) (c : SearchGroup V E) : ℕ :=
  if c.center ≠ r ∧ 3 ≤ c.edges.card ∧
      c.edges.card + 1 = (star g c.center).card then
    c.edges.card - 3
  else
    c.edges.card - 2

theorem SpanningGroups.total {L : Finset (SearchGroup V E)}
    (h : SpanningGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, 2 ≤ (star g v).card) :
    (∑ c ∈ L, (4 + searchExcess g r c)) + 2 ≤ 2 * Fintype.card E +
      (∑ v ∈ univ.erase r, (4 - (star g v).card)) := by
  let C (v : V) := L.filter fun c => c.center = v
  let B (v : V) := (C v).filter fun c => 3 ≤ c.edges.card
  have hlocal (v) : (∑ c ∈ C v, searchExcess g r c) + (if v = r then 2 else 4) ≤
      (star g v).card + (if v ≠ r then 4 - (star g v).card else 0) := by
    have hfilter : (∑ c ∈ B v, searchExcess g r c) = ∑ c ∈ C v, searchExcess g r c := by
      apply sum_subset (filter_subset _ _)
      intro c hc hn
      have hsmall : c.edges.card < 3 :=
        Nat.lt_of_not_ge fun hbig => hn (mem_filter.mpr ⟨hc,hbig⟩)
      unfold searchExcess
      split <;> omega
    rw [← hfilter]
    have hbig (c) (hc : c ∈ B v) : c ∈ L ∧ c.center = v ∧ 3 ≤ c.edges.card := by
      simpa only [B,C,mem_filter,and_assoc] using hc
    by_cases hzero : (B v).card = 0
    · rw [card_eq_zero.mp hzero,sum_empty]
      have := hd v
      by_cases hv : v = r
      · subst v
        simp
        omega
      by_cases h₃ : (star g v).card = 3
      · simp [hv,h₃]
      simp [hv,h₃]
      omega
    have hcharge : (∑ c ∈ B v, searchExcess g r c) + 2 * (B v).card ≤ (star g v).card := by
      have he : ∑ c ∈ B v, (searchExcess g r c + 2) ≤ ∑ c ∈ B v, c.edges.card := by
        refine sum_le_sum fun c hc => ?_
        have := (hbig c hc).2.2
        unfold searchExcess
        split <;> omega
      have hd' : (B v : Set (SearchGroup V E)).PairwiseDisjoint SearchGroup.edges :=
        fun c hc d he hcd => h.blocks (hbig c hc).1 (hbig d he).1 hcd
      have hsub : (B v).biUnion SearchGroup.edges ⊆ star g v := by
        intro e he
        obtain ⟨c,hc,hi⟩ := mem_biUnion.mp he
        rw [← (hbig c hc).2.1]
        exact (h.incident c (hbig c hc).1).2 hi
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2,← card_biUnion hd'] at he
      exact he.trans (card_le_card hsub)
    by_cases hvr : v = r
    · rw [if_pos hvr]
      omega
    rw [if_neg hvr]
    by_cases hone : (B v).card = 1
    · obtain ⟨c,he⟩ := card_eq_one.mp hone
      obtain ⟨hc,hv,hs⟩ := hbig c (by rw [he]; simp)
      obtain ⟨a,_,ha⟩ := h.parent_outside hc
        (mem_erase.mpr ⟨by rwa [hv],mem_univ _⟩)
      have ht := card_pos.mpr (show (star g c.center \ c.edges).Nonempty from ⟨_,ha⟩)
      rw [card_sdiff (h.incident c hc).2,hv] at ht
      have hcsize : c.edges.card < (star g v).card := Nat.lt_of_sub_pos ht
      by_cases eq : c.edges.card + 1 = (star g v).card
      · simp [he,searchExcess,hv,hvr,hs,eq]
        omega
      simp [he,searchExcess,hv,hvr,hs,eq]
      omega
    omega
  have hlocalSum :
      (∑ v, ((∑ c ∈ C v, searchExcess g r c) + if v = r then 2 else 4)) ≤
        ∑ v, ((star g v).card + if v ≠ r then 4 - (star g v).card else 0) :=
    sum_le_sum fun v _ => hlocal v
  have hpartition :
      (∑ v, ∑ c ∈ C v, searchExcess g r c) = ∑ c ∈ L, searchExcess g r c := by
    simp only [C,sum_filter]
    rw [sum_comm]
    simp
  have hoffset : (∑ v : V, if v = r then 2 else 4) =
      4 * Fintype.card V - 2 := by
    calc
      (∑ v : V, if v = r then 2 else 4) =
          (∑ v ∈ (univ : Finset V).erase r, 4) + 2 := by
            rw [← sum_erase_add (univ : Finset V)
              (fun v => if v = r then 2 else 4) (mem_univ r)]
            congr 1
            · apply sum_congr rfl
              intro v hv
              simp [(mem_erase.mp hv).1]
            · simp
      _ = 4 * Fintype.card V - 2 := by
        rw [sum_const, card_erase_of_mem (mem_univ r), card_univ]
        simp [smul_eq_mul]
        have hvpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
        omega
  have hLcard : L.card + 1 = Fintype.card V := by
    rw [h.size]
    simpa using card_erase_add_one (mem_univ r)
  have hpenalty : (∑ v : V, if v ≠ r then 4 - (star g v).card else 0) =
      ∑ v ∈ univ.erase r, (4 - (star g v).card) := by
    rw [← sum_filter]
    congr 1
    ext a
    simp
  rw [sum_add_distrib, sum_add_distrib, hpartition, hoffset, incidence_total hl, hpenalty] at hlocalSum
  have hsum : (∑ c ∈ L, (4 + searchExcess g r c)) =
      4 * L.card + ∑ c ∈ L, searchExcess g r c := by
    rw [sum_add_distrib]
    simp [mul_comm]
  rw [hsum]
  omega

#print axioms SpanningGroups.total

variable {L : Finset (SearchGroup V E)} {D : Finset E}

/-- Each edge omitted from the search counts twice in the quota.
It belongs to D, and the groups do not need it for connectivity. -/
theorem SpanningGroups.reserve (h : SpanningGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hdeg : ∀ v, 2 ≤ (star g v).card)
    {A : Finset E} (hall : L.biUnion SearchGroup.edges = A) (hout : Aᶜ ⊆ D)
    (hd : SearchQuota g r L D) :
    2 * (singles L).card + 2 ≤ D.card + Aᶜ.card +
      (∑ v ∈ univ.erase r, (4 - (star g v).card)) := by
  have hD : (D ∩ A).card = ∑ c ∈ L, (D ∩ c.edges).card := by
    rw [← hall,inter_biUnion]
    exact card_biUnion (fun a ha b hb hn =>
      (h.blocks ha hb hn).mono inter_subset_right inter_subset_right)
  have he : 2 * (∑ c ∈ L, c.edges.card) + 2 * (singles L).card =
      (∑ c ∈ L, (4 + searchExcess g r c)) + (D ∩ A).card := by
    rw [hD,h.count_singles,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    have hp := card_pos.mpr (show c.edges.Nonempty from ⟨_,(h.incident c hc).1⟩)
    rw [(hd c hc).2,searchExcess]
    split_ifs <;> omega
  rw [← card_biUnion h.blocks,hall] at he
  have hparts : D \ A = Aᶜ := by
    ext e
    exact ⟨fun h => mem_compl.mpr (mem_sdiff.mp h).2,
      fun h => mem_sdiff.mpr ⟨hout h,mem_compl.mp h⟩⟩
  have hsize := card_sdiff_add_card_inter D A
  rw [hparts] at hsize
  have := h.total hl hdeg
  have := card_compl A
  omega

#print axioms SpanningGroups.reserve

theorem SearchGroups.reserve (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hdeg : ∀ v, 2 ≤ (star g v).card)
    (hd : SearchQuota g r L D) :
    2 * (singles L).card + 2 ≤ D.card +
      (∑ v ∈ univ.erase r, (4 - (star g v).card)) := by
  simpa using h.toSpanningGroups.reserve hl hdeg h.covers_all (by simp) hd

#print axioms SearchGroups.reserve

private theorem SearchGroups.cubic_low (h : SearchGroups g r (univ.erase r) L)
    (hd : SearchQuota g r L D) (hcubic : ∀ u, (star g u).card ≤ 3) :
    D.card ≤ 1 := by
  by_cases h0 : D.Nonempty
  · obtain ⟨e,he⟩ := h0
    have hstar (a : E) (ha : a ∈ D) : ∃ c ∈ L, a ∈ c.edges ∧ c.edges = star g r := by
      obtain ⟨c,hc,hac⟩ := mem_biUnion.mp
        (show a ∈ L.biUnion SearchGroup.edges by rw [h.covers_all]; simp)
      have hpos := card_pos.mpr (show (D ∩ c.edges).Nonempty from ⟨a,mem_inter.mpr ⟨ha,hac⟩⟩)
      have hquota := (hd c hc).2
      have hle := card_le_card (h.incident c hc).2
      have := hcubic c.center
      have ht : c.edges = star g c.center := eq_of_subset_of_card_le
        (h.incident c hc).2 (by split at hquota <;> omega)
      have hr : c.center = r := by
        by_contra hn
        obtain ⟨_,_,hmiss⟩ := h.parent_outside hc (mem_erase.mpr ⟨hn,mem_univ _⟩)
        rw [ht,sdiff_self] at hmiss
        exact not_mem_empty _ hmiss
      exact ⟨c,hc,hac,hr ▸ ht⟩
    obtain ⟨c,hc,_,heq⟩ := hstar _ he
    have hsub : D ⊆ c.edges := by
      intro a ha
      obtain ⟨d,_,hi,hde⟩ := hstar a ha
      rwa [heq,← hde]
    have hq := (hd c hc).2
    rw [inter_eq_left.mpr hsub] at hq
    have := hcubic c.center
    have := card_le_card (h.incident c hc).2
    split at hq <;> omega
  simp [not_nonempty_iff_eq_empty.mp h0]

/-- The search starts at a vertex of maximum degree.
If the maximum degree is three, all edges get the higher frequency. -/
theorem SearchGroups.three_reserve (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hdeg : ∀ v, 2 ≤ (star g v).card)
    (hr : ∀ v, (star g v).card ≤ (star g r).card)
    (hd : SearchQuota g r L D) :
    ∃ A ⊆ D, ((star g r).card = 3 → A = ∅) ∧
      2 * (singles L).card + 2 ≤ A.card + (∑ v, (4 - (star g v).card)) := by
  have hq := h.reserve hl hdeg hd
  rw [← sum_erase_add univ (fun v => 4 - (star g v).card) (mem_univ r)]
  by_cases h₃ : (star g r).card = 3
  · refine ⟨∅,empty_subset _,fun _ => rfl,?_⟩
    have hd' := h.cubic_low hd fun v => (hr v).trans_eq h₃
    omega
  refine ⟨D,Subset.refl _,fun he => (h₃ he).elim,?_⟩
  omega

#print axioms SearchGroups.three_reserve

/-- If a three-edge cut isolates the center of a group, its third edge has high frequency. -/
theorem SearchGroups.no_low_third (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (hr : (star g r).card = 3 → A = ∅)
    (c : SearchGroup V E) (hcl : c ∈ L) (hs : 2 ≤ c.edges.card)
    (M : Finset E) (hM : M.card = 2)
    (e : E) (he : e ∈ A) (hn : e ∉ M) (f : V → Bool)
    (hconst : ∀ x y, x ≠ c.center → y ≠ c.center → f x = f y) :
    (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ insert e M := by
  intro hf
  have hdiff (x : V) (hx : x ≠ c.center) : f x ≠ f c.center := by
    intro hs'
    have hcon (y : V) : f y = f c.center := by
      by_cases hy : y = c.center
      · exact congrArg f hy
      exact (hconst y x hy hx).trans hs'
    have hec : e ∈ univ.filter fun a => f (g a).1 ≠ f (g a).2 := hf.symm ▸ mem_insert_self _ _
    exact (mem_filter.mp hec).2 ((hcon _).trans (hcon _).symm)
  have hstar : star g c.center = insert e M := by
    rw [← hf]
    ext a
    simp only [CycleMidpoint.star_iff hl,mem_filter,mem_univ,true_and]
    constructor
    · rintro (hv|hv)
      · rw [hv]
        exact (hdiff _ fun hy => hl a (hv.trans hy.symm)).symm
      rw [hv]
      exact hdiff _ fun hy => hl a (hy.trans hv.symm)
    intro hne
    by_contra! hj
    exact hne (hconst _ _ hj.1 hj.2)
  have hdeg : (star g c.center).card = 3 := by
    rw [hstar,card_insert_of_not_mem hn,hM]
  have hnr : c.center ≠ r := by
    intro hcr
    rw [hcr] at hdeg
    rw [hr hdeg] at he
    exact not_mem_empty _ he
  obtain ⟨p,hp,hpe⟩ := h.parent_outside hcl (mem_erase.mpr ⟨hnr,mem_univ _⟩)
  have hdis := h.incident c hcl
  have hsize : (star g c.center \ c.edges).card ≤ 1 := by
    rw [card_sdiff hdis.2,hdeg]
    omega
  have hpos := card_pos.mpr (show (star g c.center \ c.edges).Nonempty from ⟨_,hpe⟩)
  rw [card_sdiff hdis.2,hdeg] at hpos
  have ht : e ∈ star g c.center := by rw [hstar]; simp
  by_cases hmem : e ∈ c.edges
  · have hpos' := card_pos.mpr (show (D ∩ c.edges).Nonempty from ⟨e,mem_inter.mpr ⟨hA he,hmem⟩⟩)
    have := (hd c hcl).2
    split at this <;> omega
  have heq : e = p.link := card_le_one.mp hsize e (mem_sdiff.mpr ⟨ht,hmem⟩) p.link hpe
  exact (hd p hp).1 (heq ▸ hA he)

#print axioms SearchGroups.no_low_third

end
end RailBridge.Paired
