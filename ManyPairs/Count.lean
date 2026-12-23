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

theorem SearchGroups.total {L : Finset (SearchGroup V E)}
    (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, 4 ≤ (star g v).card) :
    (∑ c ∈ L, (4 + searchExcess g r c)) + 2 ≤ 2 * Fintype.card E := by
  let C (v : V) := L.filter fun c => c.center = v
  let B (v : V) := (C v).filter fun c => 3 ≤ c.edges.card
  have hlocal (v) : (∑ c ∈ C v, searchExcess g r c) + (if v = r then 2 else 4) ≤
      (star g v).card := by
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
      split <;> omega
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
        ∑ v, (star g v).card :=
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
  rw [sum_add_distrib, hpartition, hoffset, incidence_total hl] at hlocalSum
  have hsum : (∑ c ∈ L, (4 + searchExcess g r c)) =
      4 * L.card + ∑ c ∈ L, searchExcess g r c := by
    rw [sum_add_distrib]
    simp [mul_comm]
  rw [hsum]
  omega

#print axioms SearchGroups.total

variable {L : Finset (SearchGroup V E)} {D : Finset E}

theorem SearchGroups.reserve (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hdeg : ∀ v, 4 ≤ (star g v).card)
    (hd : SearchQuota g r L D) :
    2 * (singles L).card + 2 ≤ D.card := by
  have hall := h.covers_all
  have hD : D.card = ∑ c ∈ L, (D ∩ c.edges).card := by
    conv => lhs; rw [← inter_univ D,← hall,inter_biUnion]
    exact card_biUnion (fun a ha b hb hn =>
      (h.blocks ha hb hn).mono inter_subset_right inter_subset_right)
  have he : 2 * (∑ c ∈ L, c.edges.card) + 2 * (singles L).card =
      (∑ c ∈ L, (4 + searchExcess g r c)) + D.card := by
    rw [hD,h.count_singles,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    have hp := card_pos.mpr (show c.edges.Nonempty from ⟨_,(h.incident c hc).1⟩)
    rw [(hd c hc).2,searchExcess]
    split_ifs <;> omega
  rw [← card_biUnion h.blocks,hall,card_univ] at he
  have := h.total hl hdeg
  omega

#print axioms SearchGroups.reserve

end
end RailBridge.Paired
