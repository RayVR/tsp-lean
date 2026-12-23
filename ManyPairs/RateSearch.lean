import ManyPairs.RateCuts
import ManyPairs.RatePrice
import ManyPairs.SearchJoin
import Prescribed.PaidWalks

/-!
# A price bound from reduced frequencies on a quartic graph

Choose rates for the omitted edges from the cut and vertex conditions.
The other edges retain their original rates.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Except at the root, omitted edges can have frequency two ninths.
One sixth suffices if the search set has minimum degree two. -/
theorem atom_search_cost [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (ha : Connected g A)
    (r : V) (H : Finset E) (hh : H ⊆ Aᶜ)
    (hr : 2 ≤ (star g r ∩ A).card → star g r \ A ⊆ H)
    (a u : ℕ) (ha0 : 0 < a) (hu : u ≤ a) (hu2 : a ≤ 2*u)
    (hstrict : u < a → SixCuts g ∧ 4 ≤ Fintype.card V)
    (hdeg : 2*a ≤ 3*u ∨ ∀ v, 2 ≤ (star g v ∩ A).card)
    (w z : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ e ∈ A, 0 ≤ z e ∧ (2*w e ≤ 2*b + z e ∨
      ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)))
    (hm : ∀ v, ((star g v ∩ A).filter fun e => w e < b).card ≤ 1)
    (ho : ∀ e ∉ A, 2*(a : ℝ)*b ≤
      (2*(a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ))) * w e + (a : ℝ)*z e) :
    PaidWalks g w (2*b - ∑ e, z e) := by
  intro s hs
  obtain ⟨L,h,hall,hpri⟩ := spanning_search g hl A ha r (fun e => -w e)
  obtain ⟨D,hout,hd⟩ := h.low_outside hall
  let p (e : E) := if e ∈ Aᶜ ∧ e ∉ H then u else if e ∈ D then a else 2*a
  have hp (e) (he : e ∉ D) : p e = 2*a := by
    simp [p,he,show e ∈ A by simpa using (mt (fun hm => hout hm) he : e ∉ Aᶜ)]
  have hcap (e) : p e ≤ 2*a := by unfold p; split_ifs <;> omega
  have hlower (e) : u ≤ p e := by unfold p; split_ifs <;> omega
  have hmid (e) (he : e ∈ A) : a ≤ p e := by
    simp only [p,mem_compl,he,not_true_eq_false,false_and,ite_false]
    split <;> omega
  have hroot (hsize : 2 ≤ (star g r ∩ A).card) (e) (he : e ∈ star g r) : a ≤ p e := by
    by_cases heA : e ∈ A
    · exact hmid e heA
    have heH := hr hsize (mem_sdiff.mpr ⟨he,heA⟩)
    simp [p,heH,hout (hh heH)]
  have horig := h.rate_boundary hg (fun h => (hstrict h).1) hd p hlower hu2 hp hmid hdeg
  have hpair := h.rate_pair hg hstrict hd hall p hlower hu2 hp hmid hroot
  have htype (e) : p e ≤ a ∨ p e = 2*a := by unfold p; split_ifs <;> omega
  have hex (x) : ∃ e ∈ star g x, p e = 2*a := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨c,hc,he⟩ := h.link_crosses (fun u => decide (u = x)) ⟨y,x,by simp [hy]⟩
    exact ⟨c.link,mem_filter.mpr ⟨mem_univ _,he⟩,hp _ (hd c hc).1⟩
  obtain ⟨q,hq,X,he,ht,hf,hport⟩ :=
    h.many_rates hd p a hl ha0 hcap horig hg hp htype hex (fun M v hm hs _ => hpair M v hm hs)
  have hcount := h.reserve hl (fun v => by rw [hg.degree]; decide) hall hout hd
  simp only [hg.degree,Nat.sub_self,sum_const_zero,add_zero] at hcount
  have hdis := high_single hd
  obtain ⟨i,hcost⟩ := rate_price_row ha0 hdis hout hh hcount hq hf hb w z
    (fun e hn => (hi e (by simpa using hn)).1)
    (by
      intro e he
      have hA : e ∈ A := by
        by_contra hne
        exact disjoint_left.mp hdis he (hout (mem_compl.mpr hne))
      apply (hi e hA).2.resolve_right
      rw [← hall]
      exact h.single_no_parallel he)
    (by
      intro e he
      split
      · next hh' => exact ho e (mem_compl.mp hh')
      next hn =>
        have hiA : e ∈ A := by simpa using hn
        have hm' : ∀ v, ((star g v ∩ A).filter fun e => -b < -w e).card ≤ 1 :=
          fun v => by simpa only [neg_lt_neg_iff] using hm v
        have hh := h.discount hall hd _ hpri hm' e he hiA
        exact le_add_of_le_of_nonneg (by simpa using hh) (hi e hiA).1)
    hport s hs
  exact ⟨_,_,fun e _ => hl e,he i,ht i,by linarith only [hcost]⟩

#print axioms atom_search_cost


/-- A uniform excess needs no edge cover. For different excesses, three
vertices can miss the cheap edges. A rank bound pays for the extra links. -/
theorem rank_price_walk [Nontrivial V] (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (P : Finset E) (r : V) (hr : star g r ⊆ P)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, w e ≤ b) (hm : ∀ v, ((star g v).filter fun e => w e < b).card ≤ 1)
    (hw : ∀ e ∉ P, 2*b ≤ w e)
    (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3 ∨
      ∀ e ∉ P, w e = 2*b)
    {d : ℕ} (hsize : ∀ f : V → V, (∀ e ∈ P, f (g e).1 = f (g e).2) →
      4 * ((univ.image f).card - 1) + d ≤ Pᶜ.card + 3) :
    PaidWalks g w (2 * d * b / 3) := by
  let W (e : E) := if e ∈ P then 0 else w e - 2*b
  have hnw (e) : 0 ≤ W e := by
    unfold W
    split
    · exact le_rfl
    next h => exact sub_nonneg.mpr (hw e h)
  obtain ⟨A,hPA,ha,hbalance⟩ : ∃ A : Finset E, P ⊆ A ∧ Connected g A ∧
      2 * (∑ e ∈ A \ P, W e) ≤ ∑ e ∈ Aᶜ, W e := by
    rcases hd with hd|hd
    · exact weighted_search_join hl hg h6 P hd W hnw
    have h0 : ∀ e, W e = 0 := by
      intro e
      unfold W
      split
      · rfl
      next h => exact sub_eq_zero.mpr (hd e h)
    exact ⟨univ,subset_univ _,connected_of_four_cuts hg.cuts,by simp [h0]⟩
  obtain ⟨R,hs,hconn,f,hf,hcnt⟩ := cutFee_small_completion P A (by
    rw [union_eq_right.mpr hPA]
    exact ha)
  let T := P ∪ R
  have hPT : P ⊆ T := subset_union_left
  have hTA : T ⊆ A := union_subset hPA (hs.trans sdiff_subset)
  have hdiff : T \ P = R := by
    ext e
    simp only [T,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,(mem_sdiff.mp (hs h)).2⟩⟩
  have hprice : 2 * (∑ e ∈ R, W e) ≤ ∑ e ∈ Tᶜ, W e := by
    exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun e _ _ => hnw e)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (hbalance.trans (sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hTA)
        (fun e _ _ => hnw e)))
  have hcount : 3 * R.card + d ≤ Tᶜ.card + 3 := by
    have hc := card_sdiff_add_card_eq_card hPT
    rw [hdiff] at hc
    have := hsize f hf
    rw [card_compl] at this ⊢
    have := card_le_univ T
    omega
  let z (e : E) := if e ∈ T then (if e ∈ P then 0 else 2*b + 2*W e)
    else -(2*b + 4*W e) / 3
  have ht : (∑ e ∈ T, z e) = 2*b*R.card + 2*(∑ e ∈ R, W e) := by
    rw [← sum_sdiff hPT, sum_eq_zero (s := P) (fun e he => by simp [z,hPT he,he]),
      add_zero,hdiff]
    calc
      _ = ∑ e ∈ R, (2*b + 2*W e) := sum_congr rfl (fun e he =>
        by simp only [z,if_pos (show e ∈ T from mem_union_right _ he),
          if_neg (mem_sdiff.mp (hs he)).2])
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm,← mul_sum]
  have htc : (∑ e ∈ Tᶜ, z e) =
      -(2*b*Tᶜ.card + 4*(∑ e ∈ Tᶜ, W e))/3 := by
    calc
      _ = ∑ e ∈ Tᶜ, -(2*b + 4*W e) / 3 :=
        sum_congr rfl (fun e he => if_neg (mem_compl.mp he))
      _ = _ := by rw [← sum_div, sum_neg_distrib, sum_add_distrib, sum_const,
        nsmul_eq_mul,← mul_sum]; ring
  have hz : 2 * (d:ℝ) * b / 3 ≤ 2*b - ∑ e, z e := by
    have hcnt' : 3 * (R.card:ℝ) + d ≤ Tᶜ.card + 3 := by exact_mod_cast hcount
    have hnon : 0 ≤ ∑ e ∈ R, W e := sum_nonneg (fun e _ => hnw e)
    rw [← sum_add_sum_compl T z,ht,htc]
    linarith only [hprice, hnon,mul_le_mul_of_nonneg_left hcnt' hb]
  have hwalk : PaidWalks g w (2*b - ∑ e, z e) := by
    refine atom_search_cost hg hl T hconn r ∅ (empty_subset _)
      (fun _ e he => ((mem_sdiff.mp he).2 (hPT (hr (mem_sdiff.mp he).1))).elim)
      3 2 (by decide) (by decide) (by decide) (fun _ => ⟨h6,hn⟩) (.inl (by decide))
      w z hb ?_ ?_ ?_
    · intro e he
      by_cases h : e ∈ P
      · simp only [z,if_pos he,if_pos h]
        exact ⟨le_rfl,.inl (by linarith only [hp _ h])⟩
      simp only [z,if_pos he,if_neg h]
      exact ⟨by linarith only [hb,hnw e],.inl (by simp [W,h]; linarith)⟩
    · intro v
      exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hm v)
    · intro e he
      have heP : e ∉ P := mt (fun h => hPT h) he
      simp [z,W,he,heP]
      linarith
  intro p hs'
  obtain ⟨X,F,he,hx,hc,h⟩ := hwalk p hs'
  exact ⟨X,F,he,hx,hc,by linarith only [h,hz]⟩

#print axioms rank_price_walk

end
end RailBridge.Paired
