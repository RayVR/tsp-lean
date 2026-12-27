import LinkPaths.Extension

/-!
# The most restrictive prescription

A single color on the whole marked set maximizes total repair demand.
The bound holds for each set of paid edges at once. Thus one such
extension certifies every prescription on the same set.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E}

private theorem combine (hg : Connected g univ) (P A B : Finset E) :
    repairRank g A P + repairRank g B P ≤
      repairRank g ∅ P + repairRank g (A ∪ B) P := by
  suffices ((repairRank g A P : ℝ) + repairRank g B P ≤
      repairRank g ∅ P + repairRank g (A ∪ B) P) by exact_mod_cast this
  simp only [repairRank_eq_fee hg,empty_union]
  have h := fee_union (w := fun _ => 1) hg Pᶜ (B ∪ Pᶜ) A subset_union_right
  rwa [union_comm _ A,union_comm (B ∪ Pᶜ) A,← union_assoc] at h

/-- Concentrate all the free edges in one class. This can only
increase the sum of the component deficits. -/
theorem concentrate (hg : Connected g univ) (P : Finset E)
    (S : I → Finset E) (J : Finset I) :
    (∑ i ∈ J, repairRank g (S i) P) + repairRank g ∅ P ≤
      (∑ _ ∈ J, repairRank g ∅ P) + repairRank g (J.biUnion S) P := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [sum_insert hi,sum_insert hi,biUnion_insert]
    have := combine hg P (S i) (J.biUnion S)
    omega

#print axioms concentrate

variable [Fintype I] [DecidableEq I]

/-- For any marked set, it suffices to test one prescribed color. -/
theorem universal (M : Finset E) (j : I) :
    (∀ c : E → I, ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i)) ↔
    ∃ p : E → I, (∀ e ∈ M, p e = j) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  refine ⟨fun h => h (fun _ => j), ?_⟩
  rintro ⟨p,hp,hc⟩ c
  have hg : Connected g univ := connected_mono (hc j) (subset_univ _)
  let S i := M.filter fun e => c e = i
  let T i := if i = j then M else ∅
  let F i := Mᶜ.filter fun e => p e = i
  have hf (i) : Connected g (T i ∪ F i) := by
    refine connected_mono (hc i) ?_
    intro e he
    have he' := (mem_filter.mp he).2
    by_cases hm : e ∈ M
    · exact mem_union_left _ (by simpa only [T,if_pos (he'.symm.trans (hp e hm))] using hm)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hm,he'⟩)
  let b (e : E) : ℕ := if e ∈ M then 0 else 1
  suffices h : ∀ P, (∑ i, repairRank g (S i) P) ≤ ∑ e ∈ P, b e by
    obtain ⟨Y,hy,hb⟩ := repair_pack (g := fun _ => g) (S := S) (b := b)
      (fun _ => hg) h
    exact assign Y hy hb
  intro P
  have hs := concentrate hg P S univ
  have hu : univ.biUnion S = M := by ext; simp [S]
  rw [hu] at hs
  have ht := sum_replace (fun _ : I => repairRank g ∅ P)
    (fun i => repairRank g (T i) P) j univ (mem_univ _) (by intro i h; simp [T,h])
  dsimp only at ht
  rw [show T j = M by simp [T]] at ht
  calc
    _ ≤ ∑ i, repairRank g (T i) P := by omega
    _ ≤ ∑ i, (F i ∩ P).card := sum_le_sum fun i _ => repair_rank_le hg (hf i) P
    _ = ∑ e ∈ P, copies F e := (copies_sum F P).symm
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ M <;> simp [b,copies,F,he]

#print axioms universal

end
end RailBridge.Precolor
