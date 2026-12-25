import ColorBoundaries
import FreeComponents
import RepairLaw

/-!
# Monochrome cuts of paid edges

An edge is critical if it belongs to a monochrome cut with no free edge.
Count the components of the opposite color. A singleton component needs
a monochrome star. Each larger proper component has at least six edges
on its boundary before deletion of the root.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {g : E → Option V × Option V} {x : E → Bool} {P : Finset E}

/-- The edges in monochrome cuts contained in P. -/
def criticalEdges (G : E → V × V) (x : E → Bool) (P : Finset E) : Finset E :=
  P.filter fun e => ∃ y : V → Bool, y (G e).1 ≠ y (G e).2 ∧
    ∀ d, y (G d).1 ≠ y (G d).2 → d ∈ P ∧ x d = x e

/-- Only critical edges can separate different labels of a color. -/
theorem critical_of_labels (b : Bool) (f : V → V)
    (hf : ∀ e, e ∈ color x b ∨ e ∉ P → f (G e).1 = f (G e).2)
    {e : E} (he : f (G e).1 ≠ f (G e).2) : e ∈ criticalEdges G x P \ color x b := by
  have h (d) (hd : f (G d).1 ≠ f (G d).2) : d ∈ P ∧ x d ≠ b := by
    exact ⟨by_contra fun hn => hd (hf d (.inr hn)),fun heq =>
      hd (hf d (.inl (by simp [color,heq])))⟩
  obtain ⟨hp,hb⟩ := h _ he
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,fun v => decide (f v = f (G e).1),
    by simp [he.symm],fun d hd => ?_⟩,by simp [color,hb]⟩
  have hd' := h d (fun heq => hd (by simp [heq]))
  exact ⟨hd'.1,(show ∀ a c t : Bool, a ≠ t → c ≠ t → a = c by decide) _ _ _ hd'.2 hb⟩

private theorem critical_rank [Nonempty V] (hall : Connected G univ) (x : E → Bool)
    (P : Finset E) (b : Bool) :
    repairRank G (color x b) P + 1 ≤
      (clusters G (univ \ (criticalEdges G x P \ color x b)) univ).parts.card := by
  obtain ⟨f,hf,he⟩ := repair_rank_labels hall (color x b) P
  let R := criticalEdges G x P \ color x b
  have h := label_bound (g := G) (X := univ \ R) f fun e he' =>
    by_contra fun hn => (mem_sdiff.mp he').2 (critical_of_labels b f hf hn)
  rw [he] at h
  have h' : ((repairRank G (color x b) P + 1 : ℕ) : ℝ) ≤
      (clusters G (univ \ R) univ).parts.card := by
    push_cast
    linarith only [h]
  exact_mod_cast h'

private theorem critical_singleton (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (o : V) (hx : Parity g x)
    (b : Bool) {v : V}
    (hv : {v} ∈ (clusters (interior g o)
      (univ \ (criticalEdges (interior g o) x P \ color x b)) univ).parts) :
    {v} ∈ (clusters (interior g o) (univ \ P) univ).parts ∧
      ∀ e ∈ star g (some v), x e = !b := by
  have hc := component_border hv
  constructor
  · refine mem_clusters.mpr ⟨singleton_nonempty v,subset_univ _,?_,?_⟩
    · intro i hi j hj
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
    rw [across_full]
    exact disjoint_left.mpr fun e he he' =>
      (mem_sdiff.mp he).2 (mem_filter.mp (mem_sdiff.mp (hc he')).1).1
  apply singleton_forced hg (h6.simple hg hn) hx (o := o)
  intro e he
  have h : x e ≠ b := by simpa [color] using (mem_sdiff.mp (hc he)).2
  exact (show ∀ a c : Bool, a ≠ c → a = !c by decide) _ _ h

private theorem color_critical (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (o : V) (hx : Parity g x)
    (P : Finset E) (b : Bool) (r : Finset V → V)
    (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B) :
    let Q := clusters (interior g o) (univ \ P) univ
    let D := repairRank (interior g o) (color x b) P
    let S := Q.parts.filter fun B => B.card = 1 ∧ ∀ e ∈ star g (some (r B)), x e = !b
    D = 0 ∨ 3 * D + 1 ≤ (criticalEdges (interior g o) x P \ color x b).card + S.card := by
  intro Q D S
  by_cases hz : D = 0
  · exact .inl hz
  right
  letI : Nonempty V := ⟨o⟩
  let R := criticalEdges (interior g o) x P \ color x b
  let T := clusters (interior g o) (univ \ R) univ
  let L := T.parts.filter fun B => B.card = 1
  have hD : D + 1 ≤ T.parts.card := critical_rank (interior_connected hg o) x P b
  have hL : L ⊆ T.parts := filter_subset _ _
  have hS : L.card ≤ S.card := by
    apply card_le_card
    intro B hB
    obtain ⟨hb,h1⟩ := mem_filter.mp hB
    obtain ⟨v,rfl⟩ := card_eq_one.mp h1
    obtain ⟨hq,hc⟩ := critical_singleton hg h6 hn o hx b hb
    exact mem_filter.mpr ⟨hq,h1,by rw [mem_singleton.mp (hr _ hq)]; exact hc⟩
  let d (B : Finset V) := (border g (B.image some)).card
  have h₄ : L.card * 4 ≤ ∑ B ∈ L, d B := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := L) fun B hB =>
      part_four hg (T.nonempty_of_mem_parts (hL hB))
  have h₆ : (T.parts \ L).card * 6 ≤ ∑ B ∈ T.parts \ L, d B := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun B hB => ?_
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hB
    have hpos : 0 < (T.parts.erase B).card := by rw [card_erase_of_mem hb]; omega
    obtain ⟨A,hA⟩ := card_pos.mp hpos
    obtain ⟨hne,ha⟩ := mem_erase.mp hA
    obtain ⟨v,hv⟩ := T.nonempty_of_mem_parts ha
    exact large_shore h6 (T.nonempty_of_mem_parts hb)
      ⟨v,mem_compl.mpr (disjoint_left.mp (T.disjoint ha hb hne) hv)⟩
      (fun h => hb' (mem_filter.mpr ⟨hb,h⟩))
  have hu : (∑ B ∈ T.parts, d B) ≤ 2 * R.card + 4 := interior_partition_boundary hg o R
  rw [← sum_sdiff hL] at hu
  have := card_sdiff_add_card_eq_card hL
  change 3 * D + 1 ≤ R.card + S.card
  omega

/-- Count each critical edge once. The subtraction of one applies
even when only one color is disconnected. -/
theorem row_critical (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (o : V) (hx : Parity g x)
    (P : Finset E) (r : Finset V → V)
    (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B)
    (a : V → E) (ha : ∀ v, a v ∈ star g (some v)) :
    let Q := clusters (interior g o) (univ \ P) univ
    let D := ∑ b, repairRank (interior g o) (color x b) P
    let M := Q.parts.filter fun B =>
      B.card = 1 ∧ ∀ e ∈ star g (some (r B)), x e = x (a (r B))
    D = 0 ∨ 3 * D + 1 ≤ (criticalEdges (interior g o) x P).card + M.card := by
  intro Q D M
  let C := criticalEdges (interior g o) x P
  let S (b : Bool) := Q.parts.filter fun B => B.card = 1 ∧ ∀ e ∈ star g (some (r B)), x e = !b
  have hdis : Disjoint (S true) (S false) := by
    refine disjoint_left.mpr fun B hb hb' => ?_
    exact Bool.false_ne_true (((mem_filter.mp hb).2.2 _ (ha _)).symm.trans
      ((mem_filter.mp hb').2.2 _ (ha _)))
  have hs : (S true).card + (S false).card ≤ M.card := by
    rw [← card_union_of_disjoint hdis]
    apply card_le_card
    have h (b) : S b ⊆ M := by
      intro B hB
      obtain ⟨hb,h1,hc⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hb,h1,fun e he => (hc e he).trans (hc _ (ha _)).symm⟩
    exact union_subset (h _) (h _)
  have hC : (C \ color x true).card + (C \ color x false).card = C.card := by
    rw [← card_union_of_disjoint (show Disjoint (C \ color x true) (C \ color x false) from
      disjoint_left.mpr fun e => by cases h : x e <;> simp [color,h])]
    congr 1
    ext e
    cases h : x e <;> simp [color,h]
  have ht := color_critical hg h6 hn o hx P true r hr
  have hf := color_critical hg h6 hn o hx P false r hr
  dsimp only at ht hf
  unfold S Q at hs
  unfold C at hC
  rw [show D = _ from Fintype.sum_bool (fun b => repairRank (interior g o) (color x b) P)]
  omega

#print axioms row_critical

end
end RailBridge.Paired
