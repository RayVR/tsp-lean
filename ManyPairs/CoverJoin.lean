import ManyPairs.RateCuts
import ManyPairs.SearchJoin
import RegularGraphPoint
import MarkedAtoms

/-!
# A parity join with an edge-cover allowance

Add one third on an edge cover to raise the weight of each terminal cut to one or more.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private theorem cover_parity_join (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (A P : Finset E)
    (hp : ∀ v, 1 ≤ (star g v ∩ P).card) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ J : Finset E, (∀ f : V → ZMod 2,
      (∑ e ∈ J, (f (g e).1 + f (g e).2)) =
        ∑ e ∈ A, (f (g e).1 + f (g e).2)) ∧
      6 * (∑ e ∈ J, w e) ≤ (∑ e, w e) + 2 * ∑ e ∈ P, w e := by
  obtain ⟨T, _, hA, hodd⟩ := odd_endpoint_set (fun e : A => g e.val)
  let y (e : E) : ℝ := 1 / 6 + if e ∈ P then 1 / 3 else 0
  have hy (e : E) : 0 ≤ y e := by unfold y; split <;> norm_num
  have hycut (U : Finset V) (hu : Odd (U ∩ T).card) :
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    let f : V → Bool := fun v => decide (v ∈ U)
    have hoddA := (hodd U).mp hu
    obtain ⟨e, he⟩ := card_pos.mp hoddA.pos
    have hecross := (mem_filter.mp he).2
    have hnon : PathSubtour.Nonconstant f := ⟨(g e.val).1, (g e.val).2, hecross⟩
    let C := univ.filter fun e => f (g e).1 ≠ f (g e).2
    have hcard : 6 ≤ C.card + 2 * (C ∩ P).card := by
      rcases cut_size_or_star h6 f hnon with h|⟨v,h⟩
      · exact h.trans (Nat.le_add_right _ _)
      change C = star g v at h
      rw [h,hg.degree]
      have := hp v
      omega
    have hsum : (∑ e, y e * jump (f (g e).1) (f (g e).2)) = ∑ e ∈ C, y e := by
      unfold C
      rw [sum_filter]
      simp only [jump,ne_eq,ite_not,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_ite,mul_zero,mul_one]
    change 1 ≤ ∑ e, y e * jump (f (g e).1) (f (g e).2)
    rw [hsum]
    unfold y
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    have hreal : (6 : ℝ) ≤ C.card + 2 * ((C ∩ P).card : ℝ) := by exact_mod_cast hcard
    linarith only [hreal]
  obtain ⟨J, hpar, hcost⟩ := weighted_parity_set hl T y hy hycut w hw
  have hrate : (∑ e, y e * w e) =
      (∑ e, w e) / 6 + (∑ e ∈ P, w e) / 3 := by
    unfold y
    simp_rw [add_mul]
    rw [sum_add_distrib]
    have hfilter : (∑ e, (if e ∈ P then (1 / 3 : ℝ) else 0) * w e) =
        ∑ e ∈ P, (1 / 3 : ℝ) * w e := by
      rw [show (∑ e ∈ P, (1 / 3 : ℝ) * w e) =
          ∑ e, if e ∈ P then (1 / 3 : ℝ) * w e else 0 by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]]
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ P <;> simp [he]
    rw [hfilter, ← mul_sum, ← mul_sum]
    ring
  refine ⟨J, fun f => ?_, ?_⟩
  · rw [hpar f, ← hA f]
    exact sum_coe_sort A fun e => f (g e).1 + f (g e).2
  · rw [hrate] at hcost
    linarith

/-- Add a parity join to a connected set and use an edge cover for singleton cuts. -/
theorem cover_join_walk (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (A P : Finset E) (ha : Connected g A)
    (hp : ∀ v, 1 ≤ (star g v ∩ P).card) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      6 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) ≤
        6 * (∑ e ∈ A, w e) + (∑ e, w e) + 2 * ∑ e ∈ P, w e := by
  obtain ⟨J, hpar, hcost⟩ := cover_parity_join hg hl h6 A P hp w hw
  let X := A ∆ J
  let F := A ∩ J
  refine ⟨X, F, ?_, ?_, ?_⟩
  · intro f
    rw [show X = A ∆ J by rfl, sum_symmDiff, hpar f]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · apply connected_mono ha
    intro e he
    by_cases hJ : e ∈ J
    · exact mem_union_right _ (mem_inter.mpr ⟨he, hJ⟩)
    exact mem_union_left _ (by simp [X, mem_symmDiff, he, hJ])
  · have hidentity : (∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e =
        (∑ e ∈ A, w e) + ∑ e ∈ J, w e := by
      let full (Q : Finset E) := ∑ e, if e ∈ Q then w e else 0
      have hfull (Q : Finset E) : (∑ e ∈ Q, w e) = full Q := by
        unfold full
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp_rw [hfull]
      unfold full
      rw [two_mul, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases hA : e ∈ A <;> by_cases hJ : e ∈ J <;>
        simp [X, F, mem_symmDiff, hA, hJ]
    rw [hidentity]
    linarith

#print axioms cover_join_walk


/-- One half of the full price plus the price of the edge cover suffices.
The same cover pays for the component connections and the parity join. -/
theorem cover_price_walk [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (P : Finset E) (hp : ∀ v, 1 ≤ (star g v ∩ P).card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      (∑ e ∈ X, w e) + 2 * (∑ e ∈ F, w e) ≤ (∑ e, w e) / 2 + ∑ e ∈ P, w e := by
  have hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3 := by
    rw [filter_eq_empty_iff.mpr (fun v _ => Nat.ne_of_gt (hp v))]
    simp
  obtain ⟨A,hs,ha,hpA⟩ := weighted_search_join hl hg h6 P hd w hw
  obtain ⟨X,F,he,hc,hprice⟩ := cover_join_walk hg hl h6 A P ha hp w hw
  refine ⟨X,F,he,hc,?_⟩
  linarith only [hprice,hpA,sum_sdiff hs (f := w),sum_add_sum_compl A w]

#print axioms cover_price_walk

/-- No threshold on individual prices is necessary if an edge cover costs
at most one sixth of the total edge price. -/
theorem cover_price_tour [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (P : Finset E) (hp : ∀ v, 1 ≤ (star g v ∩ P).card)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (hprice : 6 * (∑ e ∈ P, c (g e).1 (g e).2) ≤ ∑ e, c (g e).1 (g e).2) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤ 4/3 * objective c (graphPoint 4 g) := by
  have hw (e : E) : 0 ≤ c (g e).1 (g e).2 := by
    have h := ct (g e).1 (g e).2 (g e).1
    rw [cz,cs (g e).2 (g e).1] at h
    linarith
  obtain ⟨X,F,he,hc,hcost⟩ := cover_price_walk hg hl h6 P hp (fun e => c (g e).1 (g e).2) hw
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour o he hc
  refine ⟨l,ht,?_⟩
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [hcost,hprice,hwalk c cs cz ct]

#print axioms cover_price_tour

end
end RailBridge.Paired
