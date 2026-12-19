import ReserveLaw
import MixedChanges
import AverageRepair

/-!
# Low-cost doubled rails for cycles of different lengths

Select a set of rails with the correct parity.
Each site keeps two or more single rails.
A minimal subset with the same parity permits complementary choices of sides.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)
    (C : Equiv.Perm (E × Bool))
    (hc : ∀ i j, site i = site j ↔ C.SameCycle i j)

include hc

theorem reserve_factors
    (hdeg : ∀ v, 3 ≤ reserveDegree site v)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (hbridge : ∀ g : V → Bool,
      (univ.filter fun i => g (site (i, false)) ≠ g (site (i, true))).card ≠ 1)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ (D : Finset E) (S : Finset (E × Bool)),
      (∑ e ∈ D, w e) ≤ (∑ e, w e) / 3 ∧
      (∀ v, 2 ≤ (univ.filter fun j : E × Bool => site j = v ∧ j.1 ∉ D).card) ∧
      ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
        (∀ i, portDegree C P (i,false) + portDegree C P (i,true) = 2) ∧
        (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) := by
  obtain ⟨Ω,_,μ,R,hμ,hs,he,hd,hm⟩ := reserve_mixture site hdeg hloop hbridge
  obtain ⟨j,hj⟩ := AverageRepair.exists_le_weighted_average
    (f := fun j => ∑ i ∈ R j, w i) hμ hs
  have hprice : (∑ i ∈ R j, w i) ≤ (∑ i, w i) / 3 := by
    refine hj.trans_eq ?_
    have heq (r : Ω) :
        μ r * (∑ i ∈ R r, w i) = ∑ i, (if i ∈ R r then μ r else 0) * w i := by
      simp [ite_mul, ← sum_filter, mul_sum]
    simp_rw [heq]
    rw [sum_comm]
    simp_rw [← sum_mul, hm, ← mul_sum]
    ring
  have hb (f : E × Bool → ZMod 2) (hf : ∀ i, f i = f (C i)) :
      ∑ i, f i = ∑ e ∈ R j, (f (e,false) + f (e,true)) := by
    let U := univ.filter fun i : E × Bool => i.1 ∉ R j
    have hzero : ∑ i ∈ U, f i = 0 := by
      rw [← sum_fiberwise U site]
      apply sum_eq_zero
      intro v _
      let T := univ.filter fun i : E × Bool => site i = v ∧ i.1 ∉ R j
      have hT : U.filter (fun i => site i = v) = T := by ext; simp [U,T,and_comm]
      rw [hT]
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide) (hd j v))
      have heq (q : E × Bool) (hq : q ∈ T) : f q = f i :=
        site_const site C hc f ((mem_filter.mp hq).2.1.trans (mem_filter.mp hi).2.1.symm)
          (fun p _ => hf p)
      rw [sum_congr rfl heq,sum_const,nsmul_eq_mul,ZMod.eq_zero_iff_even.mpr (he j v),zero_mul]
    have hu : ∑ i ∈ U, f i = ∑ e ∈ (R j)ᶜ, (f (e,false) + f (e,true)) := by
      simp only [U, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
        compl_eq_univ_sdiff, sdiff_eq_filter]
      exact sum_congr rfl fun i _ => by by_cases h : i ∈ R j <;> simp [h,add_comm]
    rw [hu] at hzero
    rw [Fintype.sum_prod_type, ← sum_add_sum_compl (R j)]
    simp only [Fintype.sum_bool,add_comm (f (_,true)), hzero,add_zero]
  obtain ⟨D,hD,S,hS⟩ := factor_bits C (R j) hb
  refine ⟨D,S,(sum_le_sum_of_subset_of_nonneg hD (fun e _ _ => hw e)).trans hprice,?_,hS⟩
  intro v
  apply (hd j v).trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,hv,hr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hv,fun ht => hr (hD ht)⟩

#print axioms reserve_factors

end CyclePorts
