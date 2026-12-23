import ManyPairs.ChargeSum
import ManyPairs.Requests

/-!
# Walks for cut weights with vertex sums above two

Search starts at a vertex of maximum degree. The total weight above two
pays for higher frequencies and extra repair links.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {D : Finset E}
    {y : E → ℝ}

open RailFold

omit [Fintype V] [DecidableEq E] in
theorem weight_at_vertex [Nontrivial V]
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ cross g y f) (v : V) :
    2 ≤ ∑ e ∈ star g v, y e := by
  obtain ⟨u,hu⟩ := exists_ne v
  have hs := hc (fun a => decide (a = v)) ⟨u,v,by simp [hu]⟩
  simpa only [star,sum_filter,cross] using hs

omit [DecidableEq E] in
theorem total_extra_weight (hl : ∀ e, (g e).1 ≠ (g e).2) (y : E → ℝ) :
    (∑ v, ((∑ e ∈ star g v, y e) - 2)) =
      2 * (∑ e, y e) - 2 * Fintype.card V := by
  have hw : (∑ v, ∑ e ∈ star g v, y e) = 2 * ∑ e, y e := by
    have heq (v) : (∑ e ∈ star g v, y e) =
        ∑ e, if (g e).1 = v ∨ (g e).2 = v then y e else 0 := by
      rw [← sum_filter]
      exact sum_congr (by ext; simp [CycleMidpoint.star_iff hl]) (fun _ _ => rfl)
    simp_rw [heq]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have hset : (univ.filter fun v => (g e).1 = v ∨ (g e).2 = v) = {(g e).1,(g e).2} := by
      ext
      simp [eq_comm]
    rw [← sum_filter,hset,sum_pair (hl e),two_mul]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hw,mul_comm (Fintype.card V : ℝ)]

#print axioms total_extra_weight

/-- The average load estimate combines the low frequencies with both kinds of repair. -/
theorem surplus_rows [Nontrivial V]
    (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ RailFold.cross g y f)
    (hb : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a)
    (hex : ∃ v, 3 ≤ (star g v).card) :
    ∃ A R : Finset E, Disjoint R A ∧
      2 * (R.card : ℝ) - (A.card : ℝ) ≤
        ((∑ v, (4 - (star g v).card) : ℕ) : ℝ) +
          (4 * (∑ e, y e) - 4 * (Fintype.card V : ℝ)) ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
        (∀ i, EvenState g (X i)) ∧ (∀ i, Connected g (X i ∪ (R \ X i))) ∧
        ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 1 else 2) := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => (star g v).card) univ_nonempty
  obtain ⟨u,hu⟩ := hex
  have hroot := hu.trans (hv u (mem_univ _))
  have hmin := support_mincut hc hy
  obtain ⟨L,h,hp⟩ := priority_groups hl hmin v y
  obtain ⟨D,hq⟩ := h.low_many
  obtain ⟨A,hA,hr,hres⟩ := h.three_reserve hl (star_lower hmin) (fun x => hv x (mem_univ _)) hq
  obtain ⟨M,hm,hdis,ht⟩ := h.marks hq
  obtain ⟨Q,I,hsize,hcost,hn,hI,havoid,hh⟩ :=
    h.pair_requests hl hd hy hc hroot hq hA hr M hm
  let B := A.filter fun e => y e = 1 ∨ ∃ j, e ∈ Q j
  have hB : B ⊆ A := filter_subset _ _
  have htot := h.cover_charge hd hy (weight_at_vertex hc) hb hp hq hA hr Q hsize hcost
    hn I hI hB (fun e he => (mem_filter.mp he).2)
  rw [total_extra_weight hl] at htot
  obtain ⟨R,_,hRA,hR,hrows⟩ := h.repaired_rows hl hmin hq (sdiff_subset.trans hA)
    M hm hdis ht I (A := A \ B)
    (by
      intro f hf e he
      obtain ⟨hea,heb⟩ := mem_sdiff.mp he
      by_contra hne
      exact heb (mem_filter.mpr ⟨hea,Or.inl (unit_on_two hc hy f hf e hne)⟩))
    havoid (by
      intro j hj e he hen f hf
      obtain ⟨hea,heb⟩ := mem_sdiff.mp he
      exact heb (mem_filter.mpr ⟨hea,(hh j hj e hea hen f hf).imp_right fun ht => ⟨j,ht⟩⟩))
  refine ⟨_,R,hRA,?_,hrows⟩
  have h₀ : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hB
  have h₁ : (R.card : ℝ) ≤ (singles L).card + (I.card : ℝ) := by exact_mod_cast hR
  have h₂ : 2 * ((singles L).card : ℝ) + 2 ≤ A.card +
      ((∑ v, (4 - (star g v).card) : ℕ) : ℝ) := by exact_mod_cast hres
  linarith only [h₀,h₁,h₂,htot]

#print axioms surplus_rows

/-- An unequal price estimate for positive edge weights with all cuts at least two. -/
theorem surplus_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ RailFold.cross g y f)
    (hb : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a)
    (w : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) ≤
        4 * (∑ e, y e) * a + ∑ e, max (w e - a) (4 * (w e - a)) := by
  by_cases hex : ∃ v, 3 ≤ (star g v).card
  · obtain ⟨A,R,hs,hh,q,hq,X,he,hhx,hbX⟩ := surplus_rows g hl hd hy hc hb hex
    obtain ⟨z,hz,hlo,hhi,heq⟩ := price_deviation hl hd w a
    have hprice := repair_price hs w z hz (fun e _ => hlo e) (fun e _ => hhi e)
    obtain ⟨i,hi⟩ := low_cost_row (a := 0) hq hs hbX w (le_rfl)
    refine ⟨_,_,he i,hhx i,?_⟩
    linarith only [hprice,hi,heq,mul_le_mul_of_nonneg_right hh ha]
  have hmin := support_mincut hc hy
  obtain ⟨X,F,he,hh,hw⟩ := degree_two_cost g hl hmin hex w ha
  refine ⟨X,F,he,hh,?_⟩
  have hsur := sum_nonneg (s := univ) (fun v _ => sub_nonneg.mpr (weight_at_vertex hc v))
  rw [total_extra_weight hl] at hsur
  linarith only [hw,ha,mul_le_mul_of_nonneg_right hsur ha]

#print axioms surplus_cost

omit [Fintype V] in
/-- At a vertex of degree four, two remaining edges together contribute at least one half. -/
theorem second_of_quarters
    (hquarter : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, (1 : ℝ)/4 ≤ y e) :
    ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a := by
  intro v hv e he l hl hel hle
  have hpair : ({e,l} : Finset E) ⊆ star g v := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨he,hl⟩
  have hrem : (star g v \ {e,l}).card = 2 := by
    rw [card_sdiff hpair,hv]
    simp [hel]
  have hh := sum_le_sum (s := star g v \ {e,l})
    (fun i hi => hquarter v hv i (mem_sdiff.mp hi).1)
  have hr := sum_sdiff (f := y) hpair
  rw [sum_pair hel] at hr
  rw [sum_const,nsmul_eq_mul,hrem] at hh
  norm_num at hh
  linarith

#print axioms second_of_quarters

/-- The cut relaxation can have vertex sums greater than two.
Only the edges at vertices of degree four need a lower bound of one quarter. -/
theorem quarter_walk [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ RailFold.cross g y f)
    (hquarter : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, (1 : ℝ)/4 ≤ y e) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((X.card : ℝ) + 2 * F.card) ≤ 4 * ∑ e, y e := by
  obtain ⟨X,F,he,hh,hw⟩ := surplus_cost g hl hd hy hc (second_of_quarters hquarter)
    (fun _ => 1) (a := 1) (by norm_num)
  exact ⟨X,F,he,hh,by simpa using hw⟩

#print axioms quarter_walk

open TSPRealTours

/-- A symmetric metric can price each support edge at most one. -/
theorem graph_cut_tour [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ RailFold.cross g y f)
    (hb : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w)
    (hprice : ∀ e, c (g e).1 (g e).2 ≤ 1) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o ≤ 4 * ∑ e, y e := by
  obtain ⟨X,F,he,hh,hw⟩ := surplus_cost g hl hd hy hc hb
    (fun _ => 1) (a := 1) (by norm_num)
  obtain ⟨l,ht,hle⟩ := parity_completion_tour o he hh
  refine ⟨l,ht,?_⟩
  have h₁ := sum_le_sum (s := X) (fun e _ => hprice e)
  have h₂ := sum_le_sum (s := F) (fun e _ => hprice e)
  have hh' : 3 * ((∑ _e ∈ X, (1 : ℝ)) + 2 * ∑ _e ∈ F, (1 : ℝ)) ≤ 4 * ∑ e, y e := by
    simpa using hw
  linarith only [h₁,h₂,hh',hle c cs cz ct]

#print axioms graph_cut_tour

end
end RailBridge.Paired
