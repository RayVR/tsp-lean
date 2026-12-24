import RepairTies

/-!
# Divide a connection into a new repair and a completion of the old one

At each set of paid edges the two color deficits and the deficit
of the old repair sum to at most the deficit of the empty set.
Integral packing gives the division for each connected edge set.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Nonempty W] {G : E → W × W} {w : E → ℝ} {x : E → Bool} {H F : Finset E}

/-- Every connected edge set F contains a repair. The rest of F
connects the old repair, even if that repair has arbitrary cost. -/
theorem divide_connection (hall : Connected G univ)
    (h : ∀ b, Connected G (color x b ∪ H)) (hF : Connected G F) :
    ∃ R ⊆ F, (∀ b, Connected G (color x b ∪ R)) ∧ Connected G (H ∪ (F \ R)) := by
  let S : Option Bool → Finset E := Option.elim' H (color x)
  let a (e : E) : ℕ := if e ∈ F then 1 else 0
  have hr (P) : (∑ i, repairRank G (S i) P) ≤ ∑ e ∈ P, a e := by
    rw [Fintype.sum_option]
    change repairRank G H P + (∑ b, repairRank G (color x b) P) ≤ _
    have hh := repair_contraction hall h P
    rw [parts_repair hall] at hh
    have hf := repair_rank_le hall (show Connected G (∅ ∪ F) by simpa) P
    simp only [a,← sum_filter,filter_mem_eq_inter,inter_comm P F,sum_const,smul_eq_mul,mul_one]
    omega
  obtain ⟨A,hA,ha⟩ := repair_pack (V := fun _ : Option Bool => W)
    (g := fun _ => G) (S := S) (b := a) (fun _ => hall) hr
  have he (e) : (if e ∈ A none then 1 else 0) +
      ((if e ∈ A (some true) then 1 else 0) + (if e ∈ A (some false) then 1 else 0))
        ≤ (if e ∈ F then 1 else 0 : ℕ) := by
    simpa only [Fintype.sum_option,Fintype.sum_bool] using ha e
  have hsub (i) : A i ⊆ F := by
    intro e h'
    by_contra hn
    have hl := (single_le_sum (f := fun j => if e ∈ A j then 1 else (0 : ℕ))
      (fun j _ => Nat.zero_le _) (mem_univ i)).trans (ha e)
    simp [a,h',hn] at hl
  refine ⟨A (some true) ∪ A (some false),union_subset (hsub _) (hsub _),?_,?_⟩
  · intro b
    apply connected_mono (hA (some b))
    apply union_subset_union Subset.rfl
    cases b
    · exact subset_union_right
    exact subset_union_left
  apply connected_mono (hA none)
  apply union_subset_union Subset.rfl
  intro e he'
  refine mem_sdiff.mpr ⟨hsub _ he',?_⟩
  have hn := he e
  rw [if_pos he',if_pos (hsub _ he')] at hn
  rw [mem_union]
  split_ifs at hn <;> simp_all only [not_or,not_false_eq_true,and_self] <;> omega

/-- The cost above the minimum tree price bounds the extra cost
of the new repair. The same statement holds for counts at all levels. -/
theorem repair_in_connection (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ b, Connected G (color x b ∪ H))
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) (hF : Connected G F) :
    ∃ R ⊆ F, (∀ b, Connected G (color x b ∪ R)) ∧
      (∑ e ∈ R, w e) + fee G w ∅ ≤ (∑ e ∈ H, w e) + ∑ e ∈ F, w e ∧
      ∀ P : Finset E, (R ∩ P).card + repairRank G ∅ P ≤ (H ∩ P).card + (F ∩ P).card := by
  obtain ⟨R,hr,hc,hl⟩ := divide_connection hall h hF
  refine ⟨R,hr,hc,?_,?_⟩
  · rw [← repair_tree_cost hall hw h hm]
    linarith only [fee_le (w := w) hall hl,sum_sdiff hr (f := w)]
  intro P
  have hb := repair_rank_le hall (show Connected G (∅ ∪ (H ∪ (F \ R))) by simpa) P
  rw [union_inter_distrib_right] at hb
  have hr' : R ∩ P ⊆ F ∩ P := inter_subset_inter hr Subset.rfl
  have hs : (F \ R) ∩ P = (F ∩ P) \ (R ∩ P) := by
    ext e
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [hs] at hb
  have hle := hb.trans (card_union_le _ _)
  have hsize := card_sdiff_add_card_eq_card hr'
  omega

#print axioms divide_connection
#print axioms repair_in_connection

end
end RailBridge.Paired
