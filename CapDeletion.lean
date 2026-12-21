import MatchingDecomposition
import ThirdsPoint
import PortHalfRound
import FactorBits
import IntegralLoads
import LineCore

/-!
# A split cover from deletions on the port cycles

Delete a matching of cycle edges. At each label, the two ports must have equal degrees.
The deleted edges and the rails at the remaining ports give a perfect matching.
-/

namespace RailBridge.Subdivision.LineCore
open Finset

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

def useArc (F : Finset (I × Bool)) (p : I × Bool) : ℕ :=
  if p ∈ F then 1 else 0

/-- Each port keeps one or two edges. The two ports keep the same number. -/
def CapComplement (R : Equiv.Perm (I × Bool)) (F : Finset (I × Bool)) : Prop :=
  (∀ p, 1 ≤ portDegree R F p) ∧
  ∀ i, portDegree R F (i,false) = portDegree R F (i,true)

/-- A change of a row can keep all port parities.
The initial rows give the odd quotas. The new rows supply connectivity. -/
theorem cover_of_port_parities (hR : ∀ p, p.1 ≠ (R p).1)
    {k : ℕ} (F : Fin (3*k) → Finset (I × Bool))
    (hp : ∀ j, CapComplement R (F j))
    (hu : ∀ p, (∑ j, useArc (F j) p) ≤ k*2)
    (f : Fin (3*k) → I × Bool → ℕ)
    (ha : ∀ j p, Odd (f j p + f j (R.symm p)) ↔ Odd (portDegree R (F j) p))
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f j p))
    (hb : ∀ j p, f j p ≤ 2) (hl : ∀ p, (∑ j, f j p) ≤ k*2) :
    SplitCover R k := by
  refine ⟨f,?_,?_,hc,hb,by simpa [Nat.mul_comm] using hl⟩
  · intro j i
    obtain ⟨_,_,hd,hm,_⟩ := split hR i
    rw [← hm, sum_union hd, side_sum_symm hR, side_sum_symm hR]
    have he := ha j (i,false)
    rw [(hp j).2 i,← ha j (i,true)] at he
    simp only [Nat.odd_iff] at he
    rw [Nat.even_iff]
    omega
  · intro i
    let a := (i,false)
    let u := fun j => useArc (F j) a + useArc (F j) (R.symm a)
    have hl (j) : 2 ≤ u j + (if Odd (u j) then 1 else 0) := by
      have h : 1 ≤ u j := (hp j).1 a
      simp only [Nat.odd_iff]
      split <;> omega
    have ht : (∑ j, u j) ≤ k*2+k*2 := by
      simp only [u,sum_add_distrib]
      exact Nat.add_le_add (hu _) (hu _)
    have h := sum_le_sum (s := univ) (fun j _ => hl j)
    rw [sum_add_distrib,← card_filter,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    simp_rw [side_sum_symm hR,ha]
    change 2 * k ≤ (univ.filter fun j => Odd (u j)).card
    omega

theorem complement_list (hR : ∀ p, p.1 ≠ (R p).1)
    {k : ℕ} (F : Fin (3*k) → Finset (I × Bool))
    (hp : ∀ j, CapComplement R (F j))
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (F j))
    (hu : ∀ p, (∑ j, useArc (F j) p) ≤ k*2) :
    SplitCover R k := by
  refine cover_of_port_parities hR F hp hu (fun j => useArc (F j)) (fun _ _ => Iff.rfl) ?_ ?_ hu
  · intro j
    change Connected _ (univ.filter fun p => 0 < useArc (F j) p)
    rw [show (univ.filter fun p => 0 < useArc (F j) p) = F j by
      ext p; by_cases e : p ∈ F j <;> simp [useArc,e]]
    exact hc j
  · intro j p
    simp only [useArc]
    split <;> decide

/-- The price test needs only the retained cycle edges.
Their individual upper bounds imply all odd incidence quotas. -/
theorem split_of_cap_price (hR : ∀ p, p.1 ≠ (R p).1)
    (ht : ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
      ∃ F, CapComplement R F ∧ Connected (fun p => (p.1,(R p).1)) F ∧
        3 * (∑ p ∈ F, w p) ≤ 2 * ∑ p, w p) :
    ∃ k, 0 < k ∧ SplitCover R k := by
  classical
  let S := {F : Finset (I × Bool) //
    CapComplement R F ∧ Connected (fun p => (p.1,(R p).1)) F}
  obtain ⟨k,hk,f,hf⟩ := uniform_load 3 (by decide)
    (fun F : S => useArc F.1) (fun _ => 2) (by
      intro w hw
      obtain ⟨F,hF,hc,hl⟩ := ht w hw
      refine ⟨⟨F,hF,hc⟩,?_⟩
      change (∑ p, (useArc F p : ℝ) * w p) ≤ _
      simp only [useArc,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,
        one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,Nat.cast_ofNat,← mul_sum]
      linarith)
  exact ⟨k,hk,complement_list hR (fun j => (f j).1) (fun j => (f j).2.1)
    (fun j => (f j).2.2) hf⟩

#print axioms split_of_cap_price
end
end RailBridge.Subdivision.LineCore

/-!
# Delete cycle edges of a perfect matching

The fractional matching at one third leaves at most two thirds of the total price.
The price can be negative. The retained set can have more than one component.
-/

namespace RailBridge.Subdivision.LineCore
open Finset

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

omit [Fintype I] [DecidableEq I] in
private theorem other_port (hR : ∀ p, p.1 ≠ (R p).1) (p) :
    R p ≠ (p.1,!p.2) ∧ R.symm p ≠ (p.1,!p.2) := by
  refine ⟨fun e => hR p (congrArg Prod.fst e).symm,fun e => ?_⟩
  apply hR (R.symm p)
  rw [R.apply_symm_apply]
  rw [e]

private theorem kept_ports (hR : ∀ p, p.1 ≠ (R p).1)
    (h2 : ∀ p, R (R p) ≠ p)
    {M : I × Bool → I × Bool → ℝ} (hM : OddMatching.Atom M)
    (hs : ∀ a b, M a b = 2 → 0 < capThirds R a b) :
    CapComplement R (univ.filter fun p => M p (R p) = 0) := by
  let F := univ.filter fun p => M p (R p) = 0
  have degree (p) :
      portDegree R F p =
        if M p (p.1,!p.2) = 2 then 2 else 1 := by
    obtain ⟨m,hm,hu⟩ := hM.exists_mate p
    have hc : m = R p ∨ m = R.symm p ∨ m = (p.1,!p.2) := by
      by_contra! h
      have h' : p ≠ R m := fun e => h.2.1 (R.eq_symm_apply.mpr e.symm)
      have := hs p m hm
      simp [capThirds,h.1,h',h.2.2] at this
    have he (q) : M p q = if q = m then 2 else 0 := by
      split
      · subst q; exact hm
      · rename_i h
        exact (hM.entries _ _).resolve_right (fun e => h (hu q e))
    obtain ⟨ha,hb⟩ := other_port hR p
    have hn : R p ≠ R.symm p := fun h => h2 p (R.eq_symm_apply.mp h)
    simp only [portDegree,F,mem_filter,mem_univ,true_and,R.apply_symm_apply,
      hM.symm (R.symm p) p,he]
    rcases hc with h|h|h <;>
      simp [h,ha,hb,hn,Ne.symm ha,Ne.symm hb,Ne.symm hn]
  refine ⟨fun p => ?_,fun i => ?_⟩
  · rw [degree]
    split <;> decide
  · rw [degree,degree]
    simp [hM.symm (i,true) (i,false)]

/-- Each cap triangle loses one or more edges. -/
def HitsTriangles (R : Equiv.Perm (I × Bool)) (F : Finset (I × Bool)) : Prop :=
  ∀ p, R (R (R p)) = p → ¬ (p ∈ F ∧ R p ∈ F ∧ R (R p) ∈ F)

omit [DecidableEq I] in
private theorem consecutive {M : I × Bool → I × Bool → ℝ} (hM : OddMatching.Atom M)
    (h2 : ∀ p, R (R p) ≠ p) (p) : M p (R p) + M (R p) (R (R p)) ≤ 2 := by
  classical
  rcases hM.entries p (R p) with ha|ha <;>
    rcases hM.entries (R p) (R (R p)) with hb|hb <;>
    try norm_num [ha,hb]
  rw [hM.symm p (R p)] at ha
  exact (h2 p ((hM.exists_mate (R p)).unique hb ha)).elim

theorem cap_price (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p) (w : I × Bool → ℝ) :
    ∃ F, CapComplement R F ∧ HitsTriangles R F ∧ 3 * (∑ p ∈ F, w p) ≤ 2 * ∑ p, w p := by
  classical
  obtain ⟨K,hK,t,M,hp,ht,hM,hm⟩ := (thirds_point R hR h4).mixture
  have hcap (p) : capThirds R p (R p) = 2/3 := by
    simp [capThirds,Ne.symm (h2 p),(other_port hR p).1]
  let cost := fun k => ∑ p, (1 - M k p (R p)/2) * w p
  have hav : (∑ k, t k * cost k) = 2/3 * ∑ p, w p := by
    simp only [cost,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    calc
      _ = ((∑ k, t k) - (∑ k, t k * M k p (R p))/2) * w p := by
        rw [sum_div,← sum_sub_distrib,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ht,hm,hcap]; ring
  obtain ⟨k,hk,hc⟩ := TightChain.exists_pos_le_weighted_mean hp ht (f := cost)
  rw [hav] at hc
  refine ⟨_,kept_ports hR h2 (hM k) ?_,?_,?_⟩
  · intro a b hb
    rw [← hm]
    exact sum_pos' (fun l _ => mul_nonneg (hp l) ((hM l).nonneg a b))
      ⟨k,mem_univ k,mul_pos hk (by rw [hb]; norm_num)⟩
  · intro p ht3 ha
    simp only [mem_filter,mem_univ,true_and] at ha
    let v l := M l p (R p) + M l (R p) (R (R p)) + M l (R (R p)) (R (R (R p)))
    have hv (l) : v l ≤ 2 := by
      have h := consecutive (hM l) h2 (R (R p))
      rw [ht3] at h
      unfold v
      rcases (hM l).entries p (R p) with ha|ha
      · linarith only [ha,consecutive (hM l) h2 (R p)]
      · rw [ht3]
        linarith only [h,ha,consecutive (hM l) h2 p]
    have hh : (∑ l, t l * (2 - v l)) = 0 := by
      simp only [v,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,ht,hm,hcap]
      norm_num
    have hz : v k = 0 := by simp [v,ha.1,ha.2.1,ha.2.2]
    exact (ne_of_gt (sum_pos' (fun l _ => mul_nonneg (hp l) (sub_nonneg.mpr (hv l)))
      ⟨k,mem_univ k,mul_pos hk (by rw [hz]; norm_num)⟩)) hh
  · have hcost : (∑ p ∈ univ.filter fun p => M k p (R p) = 0, w p) = cost k := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      rcases (hM k).entries p (R p) with h|h <;> norm_num [h]
    rw [hcost]
    linarith

#print axioms cap_price
end
end RailBridge.Subdivision.LineCore
