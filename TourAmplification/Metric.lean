import TourAmplification.Segment
import FixedLift.Contract
import MetricSplit
import ParityCompression

/-!
# Transfer both cost bounds to the same metric

Splits reduce the fractional degrees to two. The price of each tour
bounds the price of a connected even walk on the initial graph.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V E : Type} [Fintype E]
    {g : E → V × V} {s t : V} {x w : E → ℝ} {d : ℕ} {L A B D : ℝ}

theorem segments_even {S F : Finset E} [DecidableEq E]
    (he : ∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = 0)
    (hc : Connected g (S ∪ F)) :
    ∃ m, Spans g m ∧ (∀ f, Even (crossing g m f)) ∧
      price w m = (∑ e ∈ S, w e) + 2 * ∑ e ∈ F, w e := by
  let m : E → ℕ := fun e => (if e ∈ S then 1 else 0) + 2 * (if e ∈ F then 1 else 0)
  refine ⟨m,?_,?_,?_⟩
  · rintro f ⟨i,j,h⟩
    by_contra! hz
    apply h
    apply hc f _ i j
    intro e he'
    by_contra hn
    have hl : (if f (g e).1 ≠ f (g e).2 then m e else 0) ≤ crossing g m f :=
      single_le_sum (f := fun e => if f (g e).1 ≠ f (g e).2 then m e else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [if_pos hn] at hl
    have ht : m e = 0 := by omega
    rcases mem_union.mp he' with ha|ha <;> simp [m,ha] at ht
  · intro f
    have hm : (crossing g m f : ZMod 2) = 0 := by
      rw [crossing,Nat.cast_sum]
      let z (i : V) : ZMod 2 := if f i then 1 else 0
      rw [← he z, ← filter_univ_mem S, sum_filter]
      apply sum_congr rfl
      intro e _
      have htwo : (2 : ZMod 2) = 0 := by decide
      have hadd : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases h : e ∈ S <;> cases hi : f (g e).1 <;> cases hj : f (g e).2 <;>
        simp [z,m,h,hi,hj,htwo,hadd]
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hm)
  · simp only [price,m,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    rw [← filter_univ_mem S, ← filter_univ_mem F, sum_filter, sum_filter,mul_sum]
    simp [mul_ite,mul_comm (2:ℝ),ite_mul]

variable [Fintype V] [DecidableEq V] [Nontrivial V]

theorem Data.point (hx : Data d g x w L)
    (hcut : ∀ f, Nonconstant f → 2 ≤ mass g x f)
    {c : V → V → ℝ} (hs : ∀ u v, c u v = c v u)
    (ht : ∀ u v z, c u z ≤ c u v + c v z) (hw : ∀ e, c (g e).1 (g e).2 ≤ w e) :
    ∃ y, SubtourFeasible y ∧ NatScaled d y ∧ objective c y ≤ L := by
  let b (u v : V) := ∑ i, x i * edgeInd (g i).1 (g i).2 u v
  have bs (u v) : b u v = b v u :=
    sum_congr rfl fun i _ => by rw [edgeInd_symm]
  have bd (u) : b u u = 0 :=
    sum_eq_zero fun i _ => by rw [edgeInd_diag_zero (hx.distinct i) u, mul_zero]
  have bp (u v) : 0 ≤ b u v :=
    sum_nonneg fun i _ => mul_nonneg (hx.pos i) (edgeInd_nonneg _ _ _ _)
  have obj (a : V → V → ℝ) (ha : ∀ i j, a i j = a j i) :
      objective a b = ∑ i, x i * a (g i).1 (g i).2 := by
    rw [objective_comm, objective_sum a univ
      (fun i u v => x i * edgeInd (g i).1 (g i).2 u v)]
    exact sum_congr rfl fun i _ => by
      rw [objective_mul a (edgeInd (g i).1 (g i).2), objective_edge_value ha]
  have cut (U : Finset V) :
      cutWeight b U = mass g x (fun i => decide (i ∈ U)) := by
    rw [← objective_delta bs, obj _ (delta_symm U)]
    unfold mass delta
    exact sum_congr rfl fun e _ => by split <;> simp
  have hcut' : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight b U := by
    rintro U ⟨i,hi⟩ hU
    obtain ⟨j,hj⟩ := not_forall.mp (fun h => hU (eq_univ_of_forall h))
    rw [cut]
    exact hcut _ ⟨i,j,by simp [hi,hj]⟩
  have hl : objective c b ≤ L := by
    rw [obj c hs,← hx.value]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hw e) (hx.pos e)
  by_cases hd : d = 0
  · subst d
    obtain ⟨y,hy,_,hcost⟩ := exists_subtourFeasible_of_cuts bs bd bp hcut'
    exact ⟨y,hy,fun u v => ⟨0,by simp⟩,(hcost c hs ht).trans hl⟩
  have hb : NatScaled d b := by
    intro u v
    have one (e) : ∃ k : ℕ, (d : ℝ) * (x e * edgeInd (g e).1 (g e).2 u v) = k := by
      obtain ⟨i,hi⟩ := hx.scale e
      rw [← mul_assoc,hi]
      unfold edgeInd
      split_ifs
      · exact ⟨i+i,by push_cast;ring⟩
      · exact ⟨i,by simp⟩
      · exact ⟨i,by simp⟩
      · exact ⟨0,by simp⟩
    choose k hk using one
    exact ⟨∑ e, k e,by simp only [b,mul_sum,hk,Nat.cast_sum]⟩
  have hev : EvenScaledCuts d b := fun U => by rw [cut]; exact hx.parity _
  obtain ⟨y,hy,hy',_,hcost⟩ :=
    exists_fixed_subtour_of_cuts (Nat.pos_of_ne_zero hd) bs bd bp hb hev hcut' ∅
      (fun _ _ => 0) (by simp) (by simp)
  exact ⟨y,hy,hy',(hcost c hs ht).trans hl⟩

theorem Data.metric (hx : Data d g x w L) (hcut : ∀ f, Nonconstant f → 2 ≤ mass g x f)
    (r : V) (hwalk : ∀ m, Spans g m → (∀ f, Even (crossing g m f)) → A ≤ price w m) :
    ∃ c y : V → V → ℝ, SubtourFeasible y ∧ NatScaled d y ∧ objective c y ≤ L ∧
      (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) ∧
      (∀ i j k, c i k ≤ c i j + c j k) ∧
      ∀ l, IsTour r l → A ≤ pathCost c r l r := by
  classical
  have ha : Connected g univ := by
    intro f hf i j
    by_contra h
    have hb : mass g x f = 0 := sum_eq_zero fun e he => if_neg (not_not.mpr (hf e he))
    linarith [hcut f ⟨i,j,h⟩]
  obtain ⟨c,hs,hz,hn,ht,hw,hcomp⟩ := parity_compression g ha r w hx.cost
  obtain ⟨y,hy,hd,hl⟩ := hx.point hcut hs ht hw
  refine ⟨c,y,hy,hd,hl,hs,hz,hn,ht,fun l he => ?_⟩
  obtain ⟨S,F,hS,hF,hp⟩ := hcomp l he
  obtain ⟨m,hm,hq,heq⟩ := segments_even (w := w) hS hF
  exact (hwalk m hm hq).trans (heq.trans_le hp)

#print axioms Data.metric

end
end TourAmplification
