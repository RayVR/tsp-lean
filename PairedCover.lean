import RailPoint
import RegularGraphPoint
import ParityTour

/-!
# Two permutation covers with disjoint ways to connect them

For each cover, a partition of the opposite arcs gives a set of
connections in each part. Each connection uses two copies of its arcs.
All costs use the same tours.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts TSPRealTours
variable {V K : Type} {P Q : Perm V} {a : V → K}

/-- Each class of Q arcs connects the cycles of P. -/
def Links (P Q : Perm V) (a : V → K) : Prop :=
  ∀ k : K, ∀ f : V → Bool, (∀ v, f (P v) = f v) →
    (∀ v, a v = k → f (Q v) = f v) → ∀ i j, f i = f j

/-- Arc copies have distinct indices even on a common edge. -/
def arcs (P Q : Perm V) (e : Bool × V) := (e.2,if e.1 then P e.2 else Q e.2)

variable [Fintype V] [DecidableEq V]

/-- Half of the total multiplicity of each edge. -/
def point (P Q : Perm V) := graphPoint 4 (arcs P Q)

theorem point_cost (P Q : Perm V) {c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) :
    2 * objective c (point P Q) = (∑ v, c v (P v)) + ∑ v, c v (Q v) := by
  rw [point,graphPoint_cost _ _ _ hs,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [arcs,if_true,Bool.false_eq_true,if_false]
  push_cast
  ring

theorem point_half (P Q : Perm V) (i j : V) :
    ∃ m : ℕ, 2 * point P Q i j = (m:ℝ) := by
  let g := arcs P Q
  let w (e : Bool × V) : ℕ := if i = (g e).1 ∧ j = (g e).2 then 1 else 0
  refine ⟨(∑ e, w e) + ∑ e, if i = (g e).2 ∧ j = (g e).1 then 1 else 0,?_⟩
  simp only [point,graphPoint,w,g,edgeInd,sum_add_distrib,Nat.cast_add,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  push_cast
  ring

variable [Fintype K]

omit [DecidableEq V] in
private theorem Links.crossings (h : Links P Q a) {f : V → Bool}
    (hf : PathSubtour.Nonconstant f) (hp : ∀ v, f (P v) = f v) :
    Fintype.card K ≤ ∑ v, jump (f v) (f (Q v)) := by
  classical
  let S := univ.filter fun v => f v ≠ f (Q v)
  have hs (k : K) : ∃ v ∈ S, a v = k := by
    by_contra! hn
    obtain ⟨i,j,hij⟩ := hf
    apply hij
    apply h k f hp _ i j
    intro v hv
    exact (not_ne_iff.mp fun he => hn v (mem_filter.mpr ⟨mem_univ _,he⟩) hv).symm
  have he : S.image a = univ := eq_univ_of_forall fun k => mem_image.mpr (hs k)
  have hb := card_image_le (s := S) (f := a)
  rw [he,card_univ] at hb
  simpa [S,card_filter,jump,ite_not] using hb

omit [DecidableEq V] in
private theorem crosses (P : Perm V) (f : V → Bool) (h : ¬∀ v, f (P v) = f v) :
    2 ≤ ∑ v, jump (f v) (f (P v)) := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  have ht := RailMixture.transition_two P f ⟨v,Ne.symm hv⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa [jump,ite_not] using ht

theorem point_feasible {b : V → K} (hp : ∀ v, P v ≠ v) (hq : ∀ v, Q v ≠ v)
    (ha : Links P Q a) (hb : Links Q P b) (hk : 4 ≤ Fintype.card K) :
    SubtourFeasible (point P Q) := by
  apply graphPoint_feasible 4 (by decide)
  · rintro ⟨u,v⟩
    cases u <;> simp [arcs,(hp v).symm,(hq v).symm]
  · intro f
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [arcs,if_true,Bool.false_eq_true,if_false,sum_add_distrib]
    rw [Equiv.sum_comp P f,Equiv.sum_comp Q f]
    ring
  intro f hf
  rw [boundary,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [arcs,if_true,Bool.false_eq_true,if_false]
  by_cases h₁ : ∀ v, f (P v) = f v
  · exact hk.trans ((ha.crossings hf h₁).trans (Nat.le_add_left _ _))
  by_cases h₂ : ∀ v, f (Q v) = f v
  · exact hk.trans ((hb.crossings hf h₂).trans (Nat.le_add_right _ _))
  exact add_le_add (crosses P f h₁) (crosses Q f h₂)

#print axioms point_half
#print axioms point_feasible

variable [Nontrivial V]

omit [Fintype K] in
private theorem linked_row [DecidableEq K] (h : Links P Q a) (r : V) (k : K) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j t, c i t ≤ c i j + c j t) →
      pathCost c r l r ≤ (∑ i, c i (P i)) + 2 * ∑ i ∈ univ.filter (fun v => a v = k), c i (Q i) := by
  classical
  let S := univ.filter fun v => a v = k
  let e : V ⊕ (↥S × Bool) → V × V :=
    Sum.elim (fun v => (v,P v)) (fun z => (z.1.val,Q z.1.val))
  have he (f : V → 𝔽) : ∑ z, (f (e z).1 + f (e z).2) = 0 := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,e,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_bool,CharTwo.add_self_eq_zero,sum_const_zero,add_zero,sum_add_distrib]
    rw [Equiv.sum_comp P f,CharTwo.add_self_eq_zero]
  have hc (f : V → Bool) (hf : ∀ z, f (e z).1 = f (e z).2) :=
    h k f (fun v => (hf (.inl v)).symm) (fun v hv =>
      (hf (.inr (⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,true))).symm)
  obtain ⟨l,hl,hcost⟩ := parity_tour r e he hc
  refine ⟨l,hl,fun c hs hz ht => (hcost c hs hz ht).trans_eq ?_⟩
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,e,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_bool,← two_mul,← mul_sum,sum_coe_sort S (fun i => c i (Q i))]
  rfl

private theorem linked_half (h : Links P Q a) (r : V) :
    ∃ l : K → List V, (∀ k, IsTour r (l k)) ∧ ∀ c : V → V → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) → (∀ i j t, c i t ≤ c i j + c j t) →
      (∑ k, pathCost c r (l k) r) ≤
        Fintype.card K * (∑ i, c i (P i)) + 2 * ∑ i, c i (Q i) := by
  classical
  choose l hl hc using linked_row h r
  refine ⟨l,hl,fun c hs hz ht => ?_⟩
  refine (sum_le_sum fun k _ => hc k c hs hz ht).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  exact congrArg (fun z => (Fintype.card K:ℝ) * (∑ i, c i (P i)) + 2 * z)
    (sum_fiberwise univ a (fun i => c i (Q i)))

/-- With s classes on each side, 2s tours attain factor 1 + 2/s simultaneously. -/
theorem linked_tours {b : V → K} (h : Links P Q a) (h' : Links Q P b) (r : V) :
    ∃ l : Bool × K → List V, (∀ t, IsTour r (l t)) ∧ ∀ c : V → V → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) → (∀ i j t, c i t ≤ c i j + c j t) →
      (∑ t, pathCost c r (l t) r) ≤ 2 * (Fintype.card K + 2 : ℝ) * objective c (point P Q) := by
  obtain ⟨l,hl,hc⟩ := linked_half h r
  obtain ⟨m,hm,hc'⟩ := linked_half h' r
  refine ⟨fun t => if t.1 then l t.2 else m t.2,fun t => ?_,fun c hs hz ht => ?_⟩
  · dsimp only
    split
    · exact hl _
    exact hm _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false]
  linarith only [hc c hs hz ht,hc' c hs hz ht,congrArg (fun z => ((Fintype.card K:ℝ)+2)*z)
    (point_cost P Q hs)]

#print axioms linked_tours

end
end RailBridge.Lanes
