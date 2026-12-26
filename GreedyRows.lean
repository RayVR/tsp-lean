import AdaptivePrices
import LevelTrade
import Mathlib.Data.Matroid.Basic

/-!
# Signed weights on a family of bases

A minimum cost row minimizes the number of edges above each price level.
This reduces an affine inequality on the rows to inequalities for counts.
-/

namespace CutLaw

open Finset

variable {I E : Type} [Fintype I] [DecidableEq E] {H : I → Finset E}

omit [Fintype I] in
private theorem exchange (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    (i j : I) (e : E) (he : e ∈ H i \ H j) :
    ∃ f ∈ H j \ H i, ∃ k, H k = insert f ((H i).erase e) := by
  obtain ⟨f,hf,k,hk⟩ := h _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ e (mem_sdiff.mp he)
  exact ⟨f, mem_sdiff.mpr hf, k, coe_inj.mp (by rw [coe_insert,coe_erase]; exact hk)⟩

/-- A minimum weight base has as few edges as possible in each upper level set. -/
theorem minimum_levels (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    (w : E → ℝ) (j : I) (hmin : ∀ i, ∑ e ∈ H j, w e ≤ ∑ e ∈ H i, w e)
    (S : Finset E) (t : ℝ) (hS : ∀ e, e ∈ S ↔ t < w e) (i : I) :
    crossings H S j ≤ crossings H S i := by
  classical
  by_contra! hbad
  let B := univ.filter fun k => crossings H S k < crossings H S j
  obtain ⟨k,hk,hkmin⟩ := exists_min_image B (fun k => (H k \ H j).card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  have hlt := (mem_filter.mp hk).2
  have hcheap (f) (hf : f ∈ H k \ H j) : f ∉ S := by
    intro hfS
    obtain ⟨e,he,l,hl⟩ := exchange h k j f hf
    have hmore : crossings H S l ≤ crossings H S k := by
      unfold crossings
      by_cases heS : e ∈ S
      · rw [hl,inter_insert_of_mem heS,inter_erase]
        exact (card_insert_le _ _).trans_eq
          (card_erase_add_one (mem_inter.mpr ⟨hfS,(mem_sdiff.mp hf).1⟩))
      rw [hl,inter_insert_of_not_mem heS,inter_erase]
      exact card_le_card (erase_subset _ _)
    have hlB : l ∈ B := mem_filter.mpr ⟨mem_univ l, hmore.trans_lt hlt⟩
    have hsub : H l \ H j ⊂ H k \ H j := by
      rw [hl,insert_sdiff_of_mem _ (mem_sdiff.mp he).1,erase_sdiff_comm]
      exact erase_ssubset hf
    exact (not_lt.mpr (hkmin l hlB)) (card_lt_card hsub)
  have hex : ¬ S ∩ H j ⊆ H k := by
    intro hsub
    exact (not_le.mpr hlt) (card_le_card (subset_inter inter_subset_left hsub))
  obtain ⟨e,he,he'⟩ := not_subset.mp hex
  obtain ⟨heS,hej⟩ := mem_inter.mp he
  obtain ⟨f,hf,l,hl⟩ := exchange h j k e (mem_sdiff.mpr ⟨hej,he'⟩)
  have hle := hmin l
  rw [hl,sum_insert (fun hf' => (mem_sdiff.mp hf).2 (mem_erase.mp hf').2)] at hle
  linarith only [hle,add_sum_erase (H j) w hej, (hS e).mp heS, not_lt.mp (mt (hS f).mpr (hcheap f hf))]


variable [Fintype E] {q : I → ℝ}

/-- Signed weights with nonpositive total test every affine function that
is nonnegative on these bases. Only excess counts over their minimum
need a test. -/
theorem affine_of_counts [Nonempty I]
    (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    (hq : ∑ i, q i ≤ 0)
    (htest : ∀ S : Finset E, ∀ r : ℕ, (∀ i, r ≤ crossings H S i) →
      (∑ e ∈ S, mass q H e) ≤ (∑ i, q i) * r)
    (a : ℝ) (w : E → ℝ) (ha : ∀ i, 0 ≤ a + ∑ e ∈ H i, w e) :
    (∑ i, q i * (a + ∑ e ∈ H i, w e)) ≤ 0 := by
  classical
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => ∑ e ∈ H i, w e) univ_nonempty
  let f (e : E) := mass q H e - if e ∈ H j then ∑ i, q i else 0
  have hsum (S : Finset E) :
      (∑ e ∈ S, f e) = (∑ e ∈ S, mass q H e) - (∑ i, q i) * crossings H S j := by
    simp [f, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, crossings,mul_comm]
  have hsize (i : I) : (H i).card = (H j).card := by
    simpa using h.encard_isBase_eq (B₁ := (H i : Set E)) (B₂ := (H j : Set E))
      ⟨i,rfl⟩ ⟨j,rfl⟩
  have hz : ∑ e, f e = 0 := by
    rw [hsum,← crossings_mean, sum_mul]
    simp [crossings,hsize]
  obtain ⟨l,_,hl⟩ := exists_min_image (insert 0 (univ.image w)) id (insert_nonempty _ _)
  have hw (e : E) : 0 ≤ w e - l :=
    sub_nonneg.mpr (hl _ (mem_insert_of_mem (mem_image_of_mem w (mem_univ e))))
  have hs := (RailBridge.Paired.level_sums hw f (by
    intro t _
    rw [hsum]
    exact sub_nonpos.mpr (htest _ _ (minimum_levels h w j (fun i => hj i (mem_univ i)) _
      (t+l) (fun e => by simp [lt_sub_iff_add_lt]))))).1
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero] at hs
  have he : (∑ e, w e * f e) = (∑ e, w e * mass q H e) -
      (∑ i, q i) * (∑ e ∈ H j, w e) := by
    simp [f, mul_sub, sum_sub_distrib, mul_ite, ← sum_filter, ← sum_mul, mul_comm]
  rw [he] at hs
  simp only [mul_add, sum_add_distrib, ← sum_mul, mean_cost]
  linarith only [hs, mul_nonpos_of_nonpos_of_nonneg hq (ha j)]

end CutLaw
