import ShoreCorrection
import CapAlternation

/-!
# Edge sets of prescribed parity at one third of the price

Only cuts with an odd number of terminals need three edges.
Choose a cheapest copy of each pair. Keep the copy if the join uses the pair an odd number of times.
-/

namespace RailBridge.Paired
open Finset
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem price_on_pairs (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℝ) :
    ∃ c : V → V → ℝ, (∀ u v, c u v = c v u) ∧ (∀ u, c u u = 0) ∧
      (∀ e, c (g e).1 (g e).2 ≤ w e) ∧
      ∀ a : V × V, (∃ e, a = g e ∨ a = (g e).swap) →
        ∃ e, (a = g e ∨ a = (g e).swap) ∧ c a.1 a.2 = w e := by
  let P (u v : V) := univ.filter fun e => (u,v) = g e ∨ (v,u) = g e
  let c (u v : V) := if h : ((P u v).image w).Nonempty then ((P u v).image w).min' h else 0
  have hmem (u v : V) (h : (P u v).Nonempty) : c u v ∈ (P u v).image w := by
    simp only [c,dif_pos (h.image w)]
    exact min'_mem _ _
  refine ⟨c,fun u v => ?_,fun u => ?_,fun e => ?_,?_⟩
  · have h : P u v = P v u := by ext; simp [P,or_comm]
    unfold c
    simp only [h]
  · have h : P u u = ∅ := by
      ext e
      simp [P]
      intro he
      exact hl e (by rw [← he])
    simp [c,h]
  · have he : e ∈ P (g e).1 (g e).2 := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
    simp only [c,dif_pos ((show (P (g e).1 (g e).2).Nonempty from ⟨_,he⟩).image w)]
    exact min'_le _ _ (mem_image_of_mem w he)
  · rintro ⟨a,b⟩ ⟨e,he⟩
    have hn : (P a b).Nonempty := by
      refine ⟨e,mem_filter.mpr ⟨mem_univ _,he.imp_right fun h => ?_⟩⟩
      exact (congrArg Prod.swap h).trans (Prod.swap_swap _)
    obtain ⟨i,hi,hw⟩ := mem_image.mp (hmem a b hn)
    exact ⟨i,(mem_filter.mp hi).2.imp_right fun h => congrArg Prod.swap h,hw.symm⟩

private theorem keep_odd {J : Type} [Fintype J] (p : J → E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ D : Finset E, (∑ e ∈ D, w e) ≤ ∑ j, w (p j) ∧
      ∀ f : E → ZMod 2, (∑ e ∈ D, f e) = ∑ j, f (p j) := by
  let A (e : E) := univ.filter fun j => p j = e
  refine ⟨univ.filter fun e => Odd (A e).card, ?_,fun f => ?_⟩
  · rw [sum_filter,← sum_fiberwise univ p (fun j => w (p j))]
    refine sum_le_sum fun e _ => ?_
    split
    next he =>
      obtain ⟨j,hj⟩ := card_pos.mp he.pos
      have heq := (mem_filter.mp hj).2
      exact (show w e = w (p j) by rw [heq]).le.trans
        (single_le_sum (f := fun j => w (p j)) (fun _ _ => hw _) hj)
    next => exact sum_nonneg fun _ _ => hw _
  · rw [sum_filter,← sum_fiberwise univ p (fun j => f (p j))]
    refine sum_congr rfl fun e _ => ?_
    have h : (∑ j ∈ A e, f (p j)) = (A e).card • f e := by
      rw [sum_congr rfl (g := fun _ => f e) (fun _ hj => congrArg f (mem_filter.mp hj).2),sum_const]
    rw [h,nsmul_eq_mul]
    rcases Nat.even_or_odd (A e).card with h | h
    · rw [if_neg (Nat.not_odd_iff_even.mpr h),ZMod.eq_zero_iff_even.mpr h,zero_mul]
    · rw [if_pos h]
      obtain ⟨k,hk⟩ := h
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add,one_mul]

/-- Each terminal cut has at least three edges. A set without repetitions pays at most
one third of the total cost and has the prescribed odd vertices. -/
theorem third_edge_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V)
    (hc : ∀ U : Finset V, Odd (U ∩ S).card → 3 ≤ boundary g (fun v => decide (v ∈ U)))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ D : Finset E, (∀ f : V → ZMod 2,
      (∑ e ∈ D, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      3 * (∑ e ∈ D, w e) ≤ ∑ e, w e := by
  have hk (U : Finset V) (hu : Odd (U ∩ S).card) :
      3 ≤ boundary (fun e : ↥(univ : Finset E) => g e.val) (fun v => decide (v ∈ U)) := by
    apply (hc U hu).trans_eq
    exact (sum_coe_sort (univ : Finset E)
      (fun e => jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)))).symm
  obtain ⟨I,_,p,J,hJ,d,hp,ht,hd,hpar,hm⟩ := third_parities hl univ S hk
  obtain ⟨c,hs,hz,hc',hf⟩ := price_on_pairs g hl w
  have hn : (univ : Finset I).Nonempty :=
    nonempty_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  have hbound : (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) ≤
      ∑ i, p i * ((∑ e, w e) / 3) := by
    rw [hm c hs hz,← sum_mul,ht,one_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => hc' e) (by norm_num)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le hn hbound
  have ha (j : J i) : ∃ e, (d i j = g e ∨ d i j = (g e).swap) ∧
      c (d i j).1 (d i j).2 = w e := hf _ (by
    obtain ⟨e,_,he⟩ := hd i j
    exact ⟨e,he⟩)
  choose a he heq using ha
  obtain ⟨D,hD,hd'⟩ := keep_odd a w hw
  refine ⟨D,fun f => ?_,?_⟩
  · rw [hd' (fun e => f (g e).1 + f (g e).2),← hpar i f]
    refine sum_congr rfl fun j _ => ?_
    rcases he j with h|h <;> rw [h]
    exact add_comm _ _
  · have hh := le_of_mul_le_mul_left hi (hp i)
    simp_rw [heq] at hh
    linarith

#print axioms third_edge_set

/-- The negative prices determine which edges to take before the parity correction. -/
theorem signed_edge_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (S : Finset V) (hs : Even S.card) (w : E → ℝ) :
    ∃ D : Finset E, (∀ f : V → ZMod 2,
      (∑ e ∈ D, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      3 * (∑ e ∈ D, w e) ≤ ∑ e, min (w e) (2 * w e) := by
  let F := univ.filter fun e => w e < 0
  obtain ⟨T,ht,hf,_⟩ := FractionalCuts.odd_endpoint_set (fun e : F => g e.val)
  have hF (f : V → ZMod 2) : (∑ v ∈ T, f v) = ∑ e ∈ F, (f (g e).1 + f (g e).2) :=
    (hf f).symm.trans (sum_coe_sort F (fun e => f (g e).1 + f (g e).2))
  have hTS : Even (T ∆ S).card := by
    have eq := sum_symmDiff T S (fun _ => (1 : ZMod 2))
    simpa only [sum_const,nsmul_eq_mul,mul_one,ZMod.eq_zero_iff_even.mpr ht,
      ZMod.eq_zero_iff_even.mpr hs,add_zero,ZMod.eq_zero_iff_even] using eq
  have cuts (U : Finset V) (h : Odd (U ∩ (T ∆ S)).card) :
      3 ≤ boundary g (fun v => decide (v ∈ U)) := by
    apply hc
    obtain ⟨x,hx⟩ := card_pos.mp h.pos
    obtain ⟨y,_,hy⟩ : ∃ y ∈ T ∆ S, y ∉ U := by
      by_contra! H
      rw [inter_eq_right.mpr (fun i => H i)] at h
      exact (Nat.not_even_iff_odd.mpr h) hTS
    exact ⟨x,y,by simp [(mem_inter.mp hx).1,hy]⟩
  obtain ⟨D,hd,hw⟩ := third_edge_set hl (T ∆ S) cuts (fun e => |w e|) (fun e => abs_nonneg _)
  refine ⟨F ∆ D,fun f => ?_,?_⟩
  · rw [sum_symmDiff,hd f,sum_symmDiff,← hF f,← add_assoc]
    rw [show ∀ x : ZMod 2, x + x = 0 by decide,zero_add]
  · have eq : (∑ e ∈ F ∆ D, w e) = ∑ e, if e ∈ F ∆ D then w e else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [eq]
    have hs' : 3 * (∑ e ∈ D, |w e|) = ∑ e, (if e ∈ D then 3 * |w e| else 0) := by
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hs'] at hw
    rw [mul_sum]
    suffices h : (∑ e, 3 * (if e ∈ F ∆ D then w e else 0)) + ∑ e, |w e| ≤
        (∑ e, min (w e) (2 * w e)) +
        (∑ e, (if e ∈ D then 3 * |w e| else 0)) by linarith
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases hn : w e < 0
    · have he : e ∈ F := mem_filter.mpr ⟨mem_univ _,hn⟩
      by_cases hm : e ∈ D <;>
        simp [mem_symmDiff,he,hm,abs_of_neg hn,min_eq_right (show 2 * w e ≤ w e by linarith)] <;>
        linarith
    · have he : e ∉ F := by simp [F,hn]
      by_cases hm : e ∈ D <;>
        simp [mem_symmDiff,he,hm,abs_of_nonneg (le_of_not_gt hn),
          min_eq_left (show w e ≤ 2 * w e by linarith)]
      linarith

#print axioms signed_edge_set

end
end RailBridge.Paired
