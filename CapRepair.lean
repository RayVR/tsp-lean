import CapDeletion
import MarkedSplitCover

/-!
# A change of choice on full port cycles

Replace the retained edges by their complement on selected cycles.
This preserves the parities. A tree can then connect the components.
Each edge of this tree needs two copies.
-/

namespace RailBridge.Subdivision.LineCore

open Finset RailBridge.Paired
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

private theorem quarter_price {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : E → V × V) (hg : Connected g univ)
    (S A : Finset E)
    (h : ∀ l : V → V, (∀ p ∈ S, l (g p).1 = l (g p).2) →
      4 * ((univ.image l).card - 1) ≤ (A.filter fun p => l (g p).1 ≠ l (g p).2).card)
    (w : E → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ T, Connected g (S ∪ T) ∧ 4 * (∑ p ∈ T, w p) ≤ ∑ p ∈ A, w p := by
  let b := fun p => if p ∈ A then (1:ℝ)/4 else 0
  have hp : PartitionBounds (fun _ : Unit => g) (fun _ => S) (fun _ => 1) b := by
    intro P l hl
    have ht := h (l ()) (fun e he => hl () e (Or.inl he))
    have hs : (A.filter fun e => l () (g e).1 ≠ l () (g e).2) ⊆ P ∩ A := by
      intro e he
      obtain ⟨ha,hn⟩ := mem_filter.mp he
      exact mem_inter.mpr ⟨Classical.byContradiction fun hh => hn (hl () e (Or.inr hh)),ha⟩
    have hc := ht.trans (card_le_card hs)
    simp only [Fintype.sum_unique,one_mul,b,← sum_filter,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul]
    exact (show _ ≤ ((P ∩ A).card : ℝ) * (1/4) from by
      rw [mul_one_div,le_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast hc)
  obtain ⟨F,hc,ht⟩ := joint_fee (fun _ => hg) (fun _ => by norm_num) hp w hw
  refine ⟨F (), hc (),?_⟩
  simp only [Fintype.sum_unique,one_mul,b,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,← mul_sum] at ht
  linarith

def cycleChoice (K F : Finset (I × Bool)) (p : I × Bool) : Bool :=
  decide (p ∈ F) ^^ decide (p ∈ K)

omit [Fintype I] in
theorem choice_parity {K : Finset (I × Bool)} (hk : ∀ p, R p ∈ K ↔ p ∈ K)
    (F T : Finset (I × Bool)) (p) :
    Odd (rowUse (cycleChoice K F) T true p + rowUse (cycleChoice K F) T true (R.symm p)) ↔
      Odd (portDegree R F p) := by
  have he : R.symm p ∈ K ↔ p ∈ K := by simpa using (hk (R.symm p)).symm
  rw [rowUse_odd]
  simp only [cycleChoice,he,portDegree,Nat.odd_iff]
  by_cases hi : p ∈ F <;> by_cases hj : R.symm p ∈ F <;>
    by_cases ht : p ∈ K <;> simp [hi,hj,ht]

#print axioms choice_parity

/-- The price test controls the initial rows and the new rows at the same time. -/
private theorem price_change [Nonempty I]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p)
    (K : Finset (I × Bool))
    (hc : ∀ F, CapComplement R F → HitsTriangles R F → ∀ l : I → I,
      (∀ p, cycleChoice K F p = true → l p.1 = l (R p).1) →
      4 * ((univ.image l).card - 1) ≤
        ((K ∩ F).filter fun p => l p.1 ≠ l (R p).1).card)
    (u w : I × Bool → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ F T, CapComplement R F ∧
      Connected (fun p => (p.1,(R p).1)) (color (cycleChoice K F) true ∪ T) ∧
      3 * (∑ p, ((useArc F p : ℝ) * u p +
        (rowUse (cycleChoice K F) T true p : ℝ) * w p)) ≤
      2 * ∑ p, (u p + w p) := by
  let c p := u p + if p ∈ K then -(w p / 2) else w p
  obtain ⟨F,hF,htri,hprice⟩ := cap_price hR h4 h2 c
  let g (p : I × Bool) := (p.1,(R p).1)
  have hall : Connected g univ := by
    intro f hf a b
    by_contra he
    have h := h4 f ⟨a,b,he⟩
    have hz : (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1) = ∅ := by
      ext p
      simp [show f p.1 = f (R p).1 from hf p (mem_univ _)]
    simp [hz] at h
  let x := cycleChoice K F
  obtain ⟨T,hT,ht⟩ := quarter_price g hall (color x true) (K ∩ F)
    (fun l hl => hc F hF htri l (fun p h => hl p (mem_filter.mpr ⟨mem_univ _,h⟩))) w hw
  refine ⟨F,T,hF,hT,?_⟩
  have aux (p : I × Bool) :
      3 * ((useArc F p : ℝ) * u p + (rowUse (cycleChoice K F) T true p : ℝ) * w p)
        - 2 * (u p + w p) ≤
      3 * (if p ∈ F then c p else 0) - 2 * c p +
        6 * (if p ∈ T then w p else 0) - 3/2 * (if p ∈ K ∩ F then w p else 0) := by
    by_cases hk : p ∈ K <;> by_cases hf : p ∈ F <;> by_cases ht : p ∈ T <;>
      simp [c,useArc,rowUse,cycleChoice,hk,hf,ht] <;> linarith [hw p]
  have hh := sum_le_sum (s := univ) (fun p _ => aux p)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter] at hh
  simp only [sum_add_distrib]
  linarith only [hprice,ht,hh]

#print axioms price_change

/-- Each chosen cycle changes to its complement. A partition of the new components
requires four available edges for each link. -/
theorem cover_of_change [Nonempty I]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p)
    (K : Finset (I × Bool)) (hk : ∀ p, R p ∈ K ↔ p ∈ K)
    (hc : ∀ F, CapComplement R F → HitsTriangles R F → ∀ l : I → I,
      (∀ p, cycleChoice K F p = true → l p.1 = l (R p).1) →
      4 * ((univ.image l).card - 1) ≤
        ((K ∩ F).filter fun p => l p.1 ≠ l (R p).1).card) :
    ∃ k, 0 < k ∧ SplitCover R k := by
  classical
  let S := {a : Finset (I × Bool) × Finset (I × Bool) //
    CapComplement R a.1 ∧ Connected (fun p => (p.1,(R p).1))
      (color (cycleChoice K a.1) true ∪ a.2)}
  let L := fun a : S => Sum.elim (useArc a.val.1)
    (rowUse (cycleChoice K a.val.1) a.val.2 true)
  obtain ⟨k,hk',f,hf⟩ := uniform_load 3 (by decide) L (fun _ => 2) (by
    intro w hw
    obtain ⟨F,T,hF,hT,h⟩ := price_change hR h4 h2 K hc (fun p => w (.inl p))
      (fun p => w (.inr p)) (fun p => hw (.inr p))
    refine ⟨⟨(F,T),hF,hT⟩,?_⟩
    simp only [Fintype.sum_sum_type,L,Sum.elim_inl,Sum.elim_inr,Nat.cast_ofNat,← mul_sum]
    simp only [sum_add_distrib] at h
    linarith only [h])
  obtain ⟨he,ho⟩ := port_parities hR (fun i => (f i).val.1)
    (fun i => (f i).property.1) (fun p => hf (.inl p))
    (fun i => rowUse (cycleChoice K (f i).val.1) (f i).val.2 true)
    (fun i => choice_parity hk _ _)
  refine ⟨k,hk',_,he,ho,?_,fun _ => rowUse_le _ _ _,fun p => ?_⟩
  · intro i
    rw [rowUse_set]
    exact (f i).property.2
  simpa only [Nat.mul_comm k] using hf (.inr p)

#print axioms cover_of_change
end
end RailBridge.Subdivision.LineCore
