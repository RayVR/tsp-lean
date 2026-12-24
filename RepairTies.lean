import RecolorLevels

/-!
# Simultaneous choice of repairs at equal prices

For a given set of edges, a cheapest repair can minimize the
intersection with the set at each price at the same time.
A small increase of the prices on the set preserves all strict
cost inequalities between subsets.
-/

namespace RailBridge.Paired
open Finset Filter Topology
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] {G : E → W × W}
    {w : E → ℝ} {x : E → Bool} {H : Finset E}

private theorem increase_subset (w : E → ℝ) (Y : Finset E) :
    ∃ v : E → ℝ,
      (∀ A B : Finset E, (∑ d ∈ A, w d) < ∑ d ∈ B, w d →
        (∑ d ∈ A, v d) < ∑ d ∈ B, v d) ∧
      ∀ a d, w a < v d ↔ w a < w d ∨ d ∈ Y ∧ w d = w a := by
  let u (t : ℝ) (d : E) := w d + if d ∈ Y then t else 0
  have h0 (d) : u 0 d = w d := by simp [u]
  have hc (A : Finset E) : ContinuousAt (fun t => ∑ d ∈ A, u t d) 0 := by
    apply Continuous.continuousAt
    apply continuous_finset_sum
    intro d _
    by_cases h : d ∈ Y <;> simp [u,h] <;> fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A B : Finset E, (∑ d ∈ A, w d) < ∑ d ∈ B, w d →
      (∑ d ∈ A, u t d) < ∑ d ∈ B, u t d := by
    refine eventually_all.mpr fun A => eventually_all.mpr fun B => ?_
    by_cases hl : (∑ d ∈ A, w d) < ∑ d ∈ B, w d
    · exact ((hc A).eventually_lt (hc B) (by simpa only [h0] using hl)).mono
        fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hl h).elim
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a d, w d < w a → t < w a - w d := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun d => ?_
    by_cases hl : w d < w a
    · exact (eventually_lt_nhds (sub_pos.mpr hl)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hl h).elim
  have he' := ((he.and hg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin
  obtain ⟨t,⟨ht,htg⟩,ht'⟩ := he'.exists
  change 0 < t at ht'
  refine ⟨u t,ht,?_⟩
  intro a d
  by_cases hd : d ∈ Y
  · rcases lt_trichotomy (w a) (w d) with h|h|h
    · simp [u,hd,h.trans (lt_add_of_pos_right _ ht'),h]
    · simp [u,hd,h,ht']
    have hn : ¬w a < u t d := by
      simp only [u,if_pos hd]
      linarith only [htg a d h]
    simp [hn,h.le,h.ne]
  simp [u,hd]

variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- Minimize use of the set Y within each class of equal price.
The same cheapest repair attains all the minima. -/
theorem minimum_repair_ties (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d)
    (x : E → Bool) (Y : Finset E) :
    ∃ F : Finset E, (∀ b, Connected G (color x b ∪ F)) ∧
      (∀ D, (∀ b, Connected G (color x b ∪ D)) →
        (∑ e ∈ F, w e) ≤ ∑ e ∈ D, w e) ∧
      ∀ a : E, ∀ P K : Finset E, (∀ d, d ∈ P ↔ w a < w d) →
        (∀ d, d ∈ K ↔ d ∈ Y ∧ w d = w a) →
        (∑ b, repairRank G (color x b) (P ∪ K)) =
          (∑ b, repairRank G (color x b) P) + (F ∩ K).card := by
  obtain ⟨v,hv,hd⟩ := increase_subset w Y
  obtain ⟨F,hF,hm⟩ := minimum_common_repair hall v x
  have hmin (D) (hD : ∀ b, Connected G (color x b ∪ D)) :
      (∑ e ∈ F, w e) ≤ ∑ e ∈ D, w e :=
    le_of_not_gt fun h => not_lt.mpr (hm D hD) (hv D F h)
  refine ⟨F,hF,hmin,?_⟩
  intro a P K hp hk
  have hu (d) : d ∈ P ∪ K ↔ w a < v d := by rw [mem_union,hp,hk,hd]
  have hs : Disjoint (F ∩ P) (F ∩ K) := by
    refine disjoint_left.mpr fun d h₁ h₂ => ?_
    exact ((hp d).mp (mem_inter.mp h₁).2).ne (((hk d).mp (mem_inter.mp h₂).2).2.symm)
  rw [minimum_repair_level hall (hw a) hu hF hm,
    minimum_repair_level hall (hw a) hp hF hmin,inter_union_distrib_left,
    card_union_of_disjoint hs]

#print axioms minimum_repair_ties

end
end RailBridge.Paired
