import TreeRepairs

/-!
# Cheapest repairs near a prescribed tree

For any price, count the repair edges of that price outside a
prescribed tree. A single cheapest repair bounds these counts by
the excess tree counts strictly above each price.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Nonempty W] {G : E → W × W} {w : E → ℝ} {F : Finset E}

/-- One price class can use edges outside the prescribed connection
only to the extent of its excess above that class. -/
theorem repair_near_tree (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d)
    (hF : Connected G F) (x : E → Bool) :
    ∃ H : Finset E, (∀ b, Connected G (color x b ∪ H)) ∧
      (∀ D, (∀ b, Connected G (color x b ∪ D)) →
        (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) ∧
      ∀ a : E, ∀ P : Finset E, (∀ d, d ∈ P ↔ w a < w d) →
        repairRank G ∅ P + ((H \ F).filter fun d => w d = w a).card ≤ (F ∩ P).card := by
  obtain ⟨H,hH,hm,ht⟩ := minimum_repair_ties hall hw x Fᶜ
  obtain ⟨R,hr,hc,_,hk⟩ := repair_in_connection hall hw hH hm hF
  refine ⟨H,hH,hm,?_⟩
  intro a P hp
  let K := Fᶜ.filter fun d => w d = w a
  have ht' := ht a P K hp (by simp [K])
  have hl := repair_rank_pair_le hall hc (P ∪ K)
  have hs : R ∩ (P ∪ K) = R ∩ P := by
    ext d
    by_cases hd : d ∈ R
    · simp [hd,K,hr hd]
    simp [hd]
  rw [ht',hs,minimum_repair_level hall (hw a) hp hH hm] at hl
  have he : (H \ F).filter (fun d => w d = w a) = H ∩ K := by
    ext
    simp [K,and_assoc]
  rw [he]
  have hb := hk P
  omega

/-- The constant coloring turns a minimum connection into a
minimum common repair. Its level counts are the tree ranks. -/
theorem tree_level (hall : Connected G univ) (hF : Connected G F)
    (hf : fee G w ∅ = ∑ e ∈ F, w e) {t : ℝ} (ht : 0 ≤ t)
    {P : Finset E} (hp : ∀ d, d ∈ P ↔ t < w d) :
    repairRank G ∅ P = (F ∩ P).card := by
  let x : E → Bool := fun _ => false
  have h (b) : Connected G (color x b ∪ F) := connected_mono hF subset_union_right
  have hm (D) (hd : ∀ b, Connected G (color x b ∪ D)) :
      (∑ e ∈ F, w e) ≤ ∑ e ∈ D, w e := by
    rw [← hf]
    exact fee_le hall (by simpa [color,x] using hd true)
  have hu : repairRank G univ P = 0 := (repairRank_eq_zero_iff hall _ _).mpr
    (connected_mono hall subset_union_left)
  simpa [Fintype.sum_bool,x,color,hu] using minimum_repair_level hall ht hp h hm

/-- Any minimum tree contains a cheapest repair for each coloring. -/
theorem tree_choice (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d) (hF : Connected G F)
    (hf : fee G w ∅ = ∑ e ∈ F, w e) (x : E → Bool) :
    ∃ H ⊆ F, (∀ b, Connected G (color x b ∪ H)) ∧
      ∀ D, (∀ b, Connected G (color x b ∪ D)) →
        (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e := by
  obtain ⟨H,hH,hm,ht⟩ := repair_near_tree hall hw hF x
  refine ⟨H,?_,hH,hm⟩
  intro e he
  by_contra hn
  let P := univ.filter fun d => w e < w d
  have hp (d) : d ∈ P ↔ w e < w d := by simp [P]
  have hh := ht e P hp
  rw [tree_level hall hF hf (hw e) hp] at hh
  have hpos : 0 < ((H \ F).filter fun d => w d = w e).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hn⟩,rfl⟩⟩
  omega

#print axioms repair_near_tree
#print axioms tree_level
#print axioms tree_choice

end
end RailBridge.Paired
