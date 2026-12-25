import RankSwap
import DiamondSwitch
import FreeSpan

/-!
# Connections shared by two replacement rows

Consider one color at one price level. Suppose both replacements
preserve all the connections of one initial row. Their union also
preserves the connections of the other initial row. A new connection
in both replacements then gives a strict decrease in the total deficit.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {W E : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype E] [DecidableEq E]
    {G : E → W × W} {A B X Y P : Finset E}

private theorem shared_parts (hall : Connected G univ)
    (ha : Spans G A X) (hb : Spans G B X) (hu : Y ⊆ A ∪ B) :
    (clusters G A univ).parts.card + (clusters G B univ).parts.card ≤
      (clusters G X univ).parts.card + (clusters G Y univ).parts.card := by
  have h₁ := refinement_cost (g := G) (X := X ∪ A) (Y := A)
    (fun f hf e he => (mem_union.mp he).elim (ha f hf e) (hf e)) ∅
  have h₂ := refinement_cost (g := G) (X := X ∪ B) (Y := B)
    (fun f hf e he => (mem_union.mp he).elim (hb f hf e) (hf e)) ∅
  simp only [union_empty] at h₁ h₂
  have h₃ := clusters_mono (g := G) (U := univ)
    (show Y ⊆ X ∪ (A ∪ B) from hu.trans subset_union_right)
  have h₄ := clusters_mono (g := G) (U := univ) (show X ⊆ X ∪ (A ∩ B) from subset_union_left)
  have h := parts_union hall X A B
  omega

omit [Nonempty W] in
private theorem image_parts (S : Finset E) :
    clusters (id : W × W → W × W) (S.image G) univ = clusters G S univ := by
  have he : paths (id : W × W → W × W) (S.image G) univ = paths G S univ := by
    apply Setoid.ext
    intro a b
    constructor
    · intro h f hf
      apply h f
      intro d hd
      obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_inter.mp hd).1
      exact hf e (mem_inter.mpr ⟨he,by simp⟩)
    intro h f hf
    exact h f fun d hd => hf (G d) (mem_inter.mpr
      ⟨mem_image_of_mem _ (mem_inter.mp hd).1,by simp⟩)
  unfold clusters
  rw [he]

omit [Nonempty W] in
private theorem image_path {a b : W} (ha : Spans G A X) (hp : (paths G A univ).r a b) :
    Spans (id : W × W → W × W) (A.image G) (insert (a,b) (X.image G)) := by
  intro f hf d hd
  have h (e) (he : e ∈ A) := hf (G e) (mem_image_of_mem _ he)
  rcases mem_insert.mp hd with rfl|hd
  · exact hp f (fun e he => h e (mem_inter.mp he).1)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  exact ha f h e he

/-- Equality forbids a new path common to the two replacements.
The two vertices of the path need not be adjacent. -/
theorem shared_rank (hall : Connected G univ)
    (ha : Spans G (A ∪ Pᶜ) X) (hb : Spans G (B ∪ Pᶜ) X) (hu : Y ⊆ A ∪ B) :
    repairRank G A P + repairRank G B P ≤ repairRank G X P + repairRank G Y P ∧
    (repairRank G A P + repairRank G B P = repairRank G X P + repairRank G Y P →
      ∀ a b, (paths G (A ∪ Pᶜ) univ).r a b → (paths G (B ∪ Pᶜ) univ).r a b →
        (paths G (X ∪ Pᶜ) univ).r a b) := by
  have ha' : Spans G (A ∪ Pᶜ) (X ∪ Pᶜ) := fun f hf d hd =>
    (mem_union.mp hd).elim (ha f hf d) (fun h => hf d (mem_union_right _ h))
  have hb' : Spans G (B ∪ Pᶜ) (X ∪ Pᶜ) := fun f hf d hd =>
    (mem_union.mp hd).elim (hb f hf d) (fun h => hf d (mem_union_right _ h))
  have hu' : Y ∪ Pᶜ ⊆ (A ∪ Pᶜ) ∪ (B ∪ Pᶜ) := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact (mem_union.mp (hu h)).elim (fun t => mem_union_left _ (mem_union_left _ t))
        (fun t => mem_union_right _ (mem_union_left _ t))
    exact mem_union_left _ (mem_union_right _ h)
  have h := shared_parts hall ha' hb' hu'
  rw [parts_repair hall,parts_repair hall,parts_repair hall,parts_repair hall] at h
  refine ⟨by omega,fun he a b h₁ h₂ => ?_⟩
  have hi : Connected (id : W × W → W × W) univ := fun _ hf v t => hf (v,t) (mem_univ _)
  have hle := shared_parts hi (image_path ha' h₁) (image_path hb' h₂)
    (Y := (Y ∪ Pᶜ).image G) (by rw [← image_union]; exact image_mono _ hu')
  rw [image_parts,image_parts,image_parts,parts_repair hall,parts_repair hall,parts_repair hall] at hle
  apply Classical.byContradiction
  intro hmissing
  have hne : (clusters id ((X ∪ Pᶜ).image G) univ).part a ≠
      (clusters id ((X ∪ Pᶜ).image G) univ).part b := by
    rw [image_parts]
    intro heq
    have hm : b ∈ (clusters G (X ∪ Pᶜ) univ).part a := by
      rw [heq]
      exact (clusters _ _ _).mem_part (mem_univ b)
    exact hmissing (mem_part.mp hm).2.2
  have hs := join_edge (g := id) (e := (a,b)) (by simp) hne
  rw [image_parts,parts_repair hall] at hs
  omega

#print axioms shared_rank

variable {V : Type} [DecidableEq V] {g : E → V × V}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {c : (E → Bool) → ℝ}
    {δ : ℝ} {x x' y z : E → Bool}

private theorem shared_pair (hall : Connected G univ)
    (hu : X ∪ Y ⊆ A ∪ B) {T : Finset E} (ht : T ∈ ({X,Y} : Finset (Finset E)))
    (ha : Spans G (A ∪ Pᶜ) T) (hb : Spans G (B ∪ Pᶜ) T) :
    (repairRank G A P : ℝ) + repairRank G B P ≤ repairRank G X P + repairRank G Y P ∧
    ((repairRank G A P : ℝ) + repairRank G B P = repairRank G X P + repairRank G Y P →
      ∀ a b, (paths G (A ∪ Pᶜ) univ).r a b → (paths G (B ∪ Pᶜ) univ).r a b →
        (paths G (T ∪ Pᶜ) univ).r a b) := by
  rcases mem_insert.mp ht with rfl|h
  · have h := shared_rank hall ha hb (subset_union_right.trans hu)
    exact ⟨by exact_mod_cast h.1,fun he => h.2 (by exact_mod_cast he)⟩
  rw [mem_singleton] at h
  subst T
  have h := shared_rank hall ha hb (subset_union_left.trans hu)
  rw [add_comm (repairRank G Y P) (repairRank G X P)] at h
  exact ⟨by exact_mod_cast h.1,fun he => h.2 (by exact_mod_cast he)⟩

/-- At each level and color the two new rows can preserve the connections
of either initial row. The choice can vary. The charges cannot decrease.
At equality the two rows share no new path between separate parts. -/
theorem LevelCharge.common_paths
    (h : LevelCharge g G u r s w c δ) (hall : Connected G univ)
    (hx : Parity g x) (hx' : Parity g x') (hy : Parity g y) (hz : Parity g z)
    (hr : cutState (y ∘ r) = cutState (x ∘ r))
    (ht : cutState (z ∘ r) = cutState (x' ∘ r))
    (hu : ∀ b, color x b ∪ color x' b ⊆ color y b ∪ color z b)
    (hs : ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) → ∀ b,
      ∃ T ∈ ({color x b,color x' b} : Finset (Finset E)),
        Spans G (color y b ∪ Pᶜ) T ∧ Spans G (color z b ∪ Pᶜ) T) :
    c x + c x' ≤ c y + c z ∧ (c y + c z ≤ c x + c x' →
      ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) → ∀ b,
      ∀ T ∈ ({color x b,color x' b} : Finset (Finset E)),
        Spans G (color y b ∪ Pᶜ) T → Spans G (color z b ∪ Pᶜ) T →
        ∀ a d, (paths G (color y b ∪ Pᶜ) univ).r a d →
          (paths G (color z b ∪ Pᶜ) univ).r a d → (paths G (T ∪ Pᶜ) univ).r a d) := by
  have hle (l : ℝ) (hl : 0 ≤ l) (P : Finset E) (hp : ∀ e, e ∈ P ↔ l < w e)
      (b : Bool) (_ : b ∈ univ) :
      (repairRank G (color y b) P : ℝ) + repairRank G (color z b) P ≤
        repairRank G (color x b) P + repairRank G (color x' b) P := by
    obtain ⟨T,hT,ha,hb⟩ := hs l hl P hp b
    exact (shared_pair hall (hu b) hT ha hb).1
  obtain ⟨hc,he⟩ := h.pair_levels hx hx' hy hz hr ht 0
    (fun l hl P hp => by simpa only [zero_mul,add_zero] using sum_le_sum (hle l hl P hp))
  simp only [zero_mul,mul_zero,add_zero] at hc he
  refine ⟨hc,fun hcost l hl P hp b T hT ha hb => ?_⟩
  exact (shared_pair hall (hu b) hT ha hb).2
    ((sum_eq_sum_iff_of_le (hle l hl P hp)).mp (he hcost l hl P hp) b (mem_univ b))

#print axioms LevelCharge.common_paths

end
end RailBridge.Paired
