import TourAmplification.Multiply
import Mathlib.Order.WellFoundedSet

/-!
# The joint cost of a closed walk and two open walks

The three branches permit different costs in each state.
The proof selects a single minimum open walk. Use it twice.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V E : Type} [Fintype E] [Fintype V] {g : E → V × V}
    {x w : E → ℝ} {s t : V} {d : ℕ} {L A B : ℝ}

/-- A nonempty collection of walks has a cheapest member. For an empty
collection a lower bound above the given threshold suffices. -/
theorem price_floor (T : ℝ) (hw : ∀ e, 0 ≤ w e) (P : (E → ℕ) → Prop) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ m, P m → A ≤ price w m) ∧
      (A ≤ T → ∃ m, P m ∧ price w m = A) := by
  let M := {m | P m}
  by_cases h : M.Nonempty
  · have hmono : Monotone (price w) := by
      intro a b hab
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hab e)) (hw e)
    have hf := ((Pi.isPWO M).image_of_monotone hmono).isWF
    have hne := h.image (price w)
    obtain ⟨m,hm,he⟩ := hf.min_mem hne
    refine ⟨_,?_,fun a ha => hf.min_le hne ⟨a,ha,rfl⟩,fun _ => ⟨m,hm,he⟩⟩
    rw [← he]
    exact sum_nonneg fun e _ => mul_nonneg (hw e) (Nat.cast_nonneg _)
  refine ⟨max 0 T + 1,by linarith [le_max_left 0 T],
    fun m hm => (h ⟨m,hm⟩).elim,?_⟩
  intro ha
  linarith [le_max_right 0 T]

/-- At four thirds the link price cancels. Each nonterminal cut needs
weight two. Each cut between the terminals needs only one. -/
theorem Data.joint (hg : Data d g x w L) (hd : Even d) (hne : s ≠ t)
    (hcuts : ∀ f : V → Bool, Nonconstant f →
      (if f s = f t then 2 else 1) ≤ mass g x f)
    (h : ∀ (U : Type) [Fintype U] [DecidableEq U], 3 ≤ Fintype.card U →
      ∀ (r : U) (y : U → U → ℝ), SubtourFeasible y → NatScaled d y →
      ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4/3 : ℝ) * objective c y) :
    ∃ m n, Spans g m ∧ Ends g m s t 0 ∧ Spans g n ∧ Ends g n s t 1 ∧
      price w m + 2*price w n ≤ 4*L := by
  obtain ⟨A,ha,hA,ha'⟩ := price_floor (4*L) hg.cost (fun m => Spans g m ∧ Ends g m s t 0)
  obtain ⟨B,hb,hB,hb'⟩ := price_floor (4*L) hg.cost (fun m => Spans g m ∧ Ends g m s t 1)
  let C := max 0 (B-A)
  have hc : 0 ≤ C := le_max_left _ _
  have hba : B ≤ A + C := by linarith [show B-A ≤ C from le_max_right _ _]
  have hg' : Segment d g x w s t L A B (A+2*C) := by
    refine ⟨hg,hne,hcuts,fun m hs he => hA _ ⟨hs,he⟩,fun m hs he => hB _ ⟨hs,he⟩,?_⟩
    intro m _ _
    have hm : 0 ≤ price w m := sum_nonneg fun e _ =>
      mul_nonneg (hg.cost e) (Nat.cast_nonneg _)
    linarith
  have hj := hg'.joint hd hc (by linarith) hba (by norm_num) h
  obtain ⟨m,hm,hm'⟩ := ha' (by linarith)
  obtain ⟨n,hn,hn'⟩ := hb' (by linarith)
  exact ⟨m,n,hm.1,hm.2,hn.1,hn.2,by rw [hm',hn']; linarith⟩

#print axioms Data.joint

end
end TourAmplification
