import TurnIncrement
import FixedLift.Contract

/-!
# Maximal fractional splitting with denominator control

Visit each pair of rows one time. Increase the common entry until
one row is full or a shore becomes tight. Each of these events persists.
The row slacks and half the shore slacks keep the denominator of the entries.
-/

namespace FractionalCuts

open Finset PairMeanCost
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private def splitResidual (z : W → W → ℝ) (i : W) : ℝ := 2 - ∑ j, z i j

private def splitDeficit (z : W → W → ℝ) (A : Finset W) : ℝ :=
  2 * (A.card : ℝ) - crossWeight z A A

private structure SplitPairFeasible (z : W → W → ℝ) : Prop where
  symm : ∀ i j, z i j = z j i
  diag : ∀ i, z i i = 0
  nonneg : ∀ i j, 0 ≤ z i j
  row_le : ∀ i, ∑ j, z i j ≤ 2
  shores : ∀ A : Finset W, A.Nonempty → A ≠ univ → 2 ≤ splitDeficit z A

private def PairTight (z : W → W → ℝ) (i j : W) : Prop :=
  i ≠ j → 0 < splitResidual z i → 0 < splitResidual z j →
    ∃ A : Finset W, A.Nonempty ∧ A ≠ univ ∧ splitDeficit z A = 2 ∧ i ∈ A ∧ j ∈ A

omit [DecidableEq W] in
private theorem PairTight.mono {z y : W → W → ℝ} {i j : W} (h : PairTight z i j)
    (hy : SplitPairFeasible y) (hle : ∀ a b, z a b ≤ y a b) : PairTight y i j := by
  intro hij hi hj
  have hr (a : W) : splitResidual y a ≤ splitResidual z a :=
    sub_le_sub_left (sum_le_sum fun b _ => hle a b) _
  obtain ⟨A,ha,hb,he,hf⟩ := h hij (hi.trans_le (hr i)) (hj.trans_le (hr j))
  refine ⟨A,ha,hb,le_antisymm (le_trans ?_ he.le) (hy.shores A ha hb),hf⟩
  exact sub_le_sub_left (sum_le_sum fun a _ => sum_le_sum fun b _ => hle a b) _

private def increase (z : W → W → ℝ) (i j : W) (t : ℝ) (a b : W) : ℝ :=
  z a b + t * edgeInd i j a b

omit [Fintype W] in
theorem scaled_edge_add {d : ℕ} {z : W → W → ℝ} {i j : W} {t : ℝ}
    (hd : NatScaled d z) (htd : ∃ k : ℤ, (d : ℝ) * t = k)
    (hn : ∀ a b, 0 ≤ z a b + t * edgeInd i j a b) :
    NatScaled d (fun a b => z a b + t * edgeInd i j a b) := by
  obtain ⟨m,hm⟩ := htd
  apply natScaled_of_int hn
  intro a b
  obtain ⟨k,hk⟩ := hd a b
  refine ⟨k + m * ((if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)),?_⟩
  rw [mul_add, ← mul_assoc, hk, hm]
  simp [edgeInd,apply_ite (Int.cast : ℤ → ℝ)]

omit [Fintype W] in
private theorem splitDeficit_increase (z : W → W → ℝ) (i j : W)
    (t : ℝ) (A : Finset W) :
    splitDeficit (increase z i j t) A = splitDeficit z A -
      if i ∈ A ∧ j ∈ A then 2 * t else 0 := by
  unfold splitDeficit crossWeight increase edgeInd
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_ite_pair]
  by_cases h : i ∈ A <;> by_cases k : j ∈ A <;> simp [h,k]
  ring

private theorem saturate_pair {z : W → W → ℝ} (hz : SplitPairFeasible z) (i j : W) :
    ∃ y, SplitPairFeasible y ∧ (∀ a b, z a b ≤ y a b) ∧
      (∀ d, NatScaled d z → NatScaled d y) ∧ PairTight y i j := by
  classical
  by_cases hij : i = j
  · exact ⟨z,hz,fun _ _ => le_rfl,fun _ h => h,fun h => (h hij).elim⟩
  let S := univ.filter fun A : Finset W => A.Nonempty ∧ A ≠ univ ∧ i ∈ A ∧ j ∈ A
  let f := fun A : Finset W => (splitDeficit z A - 2) / 2
  let B := insert (splitResidual z i) (insert (splitResidual z j) (S.image f))
  let t := B.min' (insert_nonempty _ _)
  have hmem : t ∈ B := min'_mem _ _
  have hlo (x) (h : x ∈ B) : t ≤ x := min'_le _ _ h
  have hi : t ≤ splitResidual z i := hlo _ (mem_insert_self _ _)
  have hj : t ≤ splitResidual z j := hlo _ (mem_insert_of_mem (mem_insert_self _ _))
  have hor : t = splitResidual z i ∨ t = splitResidual z j ∨ ∃ A ∈ S, f A = t := by
    simpa only [B,mem_insert,mem_image] using hmem
  have ht : 0 ≤ t := by
    rcases hor with h | h | ⟨A,hA,h⟩
    · rw [h]; exact sub_nonneg.mpr (hz.row_le _)
    · rw [h]; exact sub_nonneg.mpr (hz.row_le _)
    obtain ⟨ha,hb,_⟩ := (mem_filter.mp hA).2
    rw [← h]
    exact div_nonneg (sub_nonneg.mpr (hz.shores _ ha hb)) (by norm_num)
  let y := increase z i j t
  have hr (a : W) : ∑ b, y a b ≤ 2 := by
    simp only [y,increase,sum_add_distrib,← mul_sum,sum_edgeInd]
    unfold splitResidual at hi hj
    by_cases ha : a = i
    · subst a; simp [hij]; linarith
    by_cases hb : a = j
    · subst a; simp [Ne.symm hij]; linarith
    simpa [ha,hb] using hz.row_le a
  have hy : SplitPairFeasible y := by
    refine ⟨fun a b => ?_,fun a => ?_,fun a b => ?_,hr,?_⟩
    · simp [y,increase,hz.symm,edgeInd_symm]
    · simp [y,increase,hz.diag,edgeInd_diag_zero hij]
    · exact add_nonneg (hz.nonneg a b) (mul_nonneg ht (edgeInd_nonneg _ _ _ _))
    intro A ha hb
    rw [show y = increase z i j t from rfl,splitDeficit_increase]
    split
    · next hm =>
      have hA : A ∈ S := mem_filter.mpr ⟨mem_univ _,ha,hb,hm⟩
      have h := hlo (f A) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f hA)))
      unfold f at h
      linarith
    · simpa using hz.shores _ ha hb
  refine ⟨y,hy,fun a b => le_add_of_nonneg_right (mul_nonneg ht (edgeInd_nonneg _ _ _ _)),?_,?_⟩
  · intro d hd
    have hres (a : W) : ∃ k : ℤ, (d : ℝ) * splitResidual z a = k := by
      obtain ⟨k,hk⟩ := scaled_sum hd a univ
      refine ⟨2*d-(k : ℤ),?_⟩
      unfold splitResidual
      push_cast
      linarith
    have htd : ∃ k : ℤ, (d : ℝ) * t = k := by
      rcases hor with h | h | ⟨A,_,h⟩
      · rw [h]; exact hres _
      · rw [h]; exact hres _
      obtain ⟨k,hk⟩ := scaled_cross_self_even hz.symm hz.diag hd A
      refine ⟨(d : ℤ) * A.card - k - d,?_⟩
      rw [← h]
      unfold f splitDeficit
      push_cast
      linarith
    exact scaled_edge_add hd htd hy.nonneg
  · intro _ hri hrj
    simp only [splitResidual,y,increase,sum_add_distrib,← mul_sum,sum_edgeInd,if_pos,
      ↓reduceIte,hij,Ne.symm hij,zero_add,add_zero,mul_one] at hri hrj
    rcases hor with h | h | ⟨A,hA,h⟩
    · unfold splitResidual at h; linarith
    · unfold splitResidual at h; linarith
    obtain ⟨ha,hb,hm⟩ := (mem_filter.mp hA).2
    refine ⟨A,ha,hb,?_,hm⟩
    rw [show y = increase z i j t from rfl,splitDeficit_increase,if_pos hm]
    unfold f at h
    linarith

private theorem saturate {z₀ : W → W → ℝ} (hz₀ : SplitPairFeasible z₀)
    (F : Finset (W × W)) :
    ∃ z, SplitPairFeasible z ∧ (∀ i j, z₀ i j ≤ z i j) ∧
      (∀ d, NatScaled d z₀ → NatScaled d z) ∧ ∀ p ∈ F, PairTight z p.1 p.2 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨z₀,hz₀,fun _ _ => le_rfl,fun _ h => h,by simp⟩
  | @insert p F _ ih =>
    obtain ⟨z,hz,hl,hd,hp⟩ := ih
    obtain ⟨y,hy,hle,hd',hp'⟩ := saturate_pair hz p.1 p.2
    refine ⟨y,hy,fun i j => (hl i j).trans (hle i j),fun d h => hd' d (hd d h),?_⟩
    intro q hq
    rcases mem_insert.mp hq with h | h
    · exact h.symm ▸ hp'
    exact (hp q h).mono hy hle

/-- The result dominates the initial table. Each deficient pair lies in a tight shore. -/
theorem split_maximum (z₀ : W → W → ℝ)
    (hs₀ : ∀ i j, z₀ i j = z₀ j i) (hd₀ : ∀ i, z₀ i i = 0)
    (hn₀ : ∀ i j, 0 ≤ z₀ i j) (hr₀ : ∀ i, ∑ j, z₀ i j ≤ 2)
    (hdef₀ : ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ 2 * (A.card : ℝ) - crossWeight z₀ A A) :
    ∃ z : W → W → ℝ,
      (∀ i j, z₀ i j ≤ z i j) ∧
      (∀ i j, z i j = z j i) ∧
      (∀ i, z i i = 0) ∧
      (∀ i j, 0 ≤ z i j) ∧
      (∀ i, ∑ j, z i j ≤ 2) ∧
      (∀ A : Finset W, A.Nonempty → A ≠ univ →
        2 ≤ 2 * (A.card : ℝ) - crossWeight z A A) ∧
      (∀ d, NatScaled d z₀ → NatScaled d z) ∧
      ∀ i j, i ≠ j → 0 < 2 - ∑ k, z i k → 0 < 2 - ∑ k, z j k →
        ∃ A : Finset W, A.Nonempty ∧ A ≠ univ ∧
          2 * (A.card : ℝ) - crossWeight z A A = 2 ∧ i ∈ A ∧ j ∈ A := by
  let hz₀ : SplitPairFeasible z₀ := ⟨hs₀,hd₀,hn₀,hr₀,hdef₀⟩
  obtain ⟨z,hz,hlower,hd,hp⟩ := saturate hz₀ univ
  exact ⟨z,hlower,hz.symm,hz.diag,hz.nonneg,hz.row_le,hz.shores,hd,
    fun i j => hp (i,j) (mem_univ _)⟩

#print axioms split_maximum

end
end FractionalCuts
