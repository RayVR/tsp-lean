import TreeBill

/-!
# The saving on the omitted edge

At a balanced price, a positive edge lies on a cut where all edges
cost at least as much. Granting that edge for free saves its full
price from the minimum tree. This also holds for each unit price level.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype J]
    {G : E → V × V} {w : E → ℝ} {d : E} {T : Finset E}
    {q : J → ℝ} {y : J → E → Bool}

private theorem fee_cut_saving (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    {H : Finset E} (f : V → Bool) (hd : f (G d).1 ≠ f (G d).2)
    (hh : ∀ e ∈ H, f (G e).1 = f (G e).2)
    (hf : ∀ e, w e < w d → f (G e).1 = f (G e).2) :
    fee G w (insert d H) + w d = fee G w H := by
  have hu := fee_purchase hall hw H {d}
  rw [sum_singleton,union_comm H,← insert_eq,add_comm] at hu
  refine le_antisymm ?_ hu
  let A := univ.filter fun a => f (G a).1 = f (G a).2
  have ha : H ⊆ A := fun a h => mem_filter.mpr ⟨mem_univ _,hh a h⟩
  have hb : 1 + (clusters G (insert d A) univ).parts.card ≤ (clusters G A univ).parts.card := by
    have hn : ¬ Spans G A {d} := fun h => hd
      (h f (fun _ he => (mem_filter.mp he).2) d (mem_singleton_self _))
    have hl := bridge_count (g := G) (F := A) (D := {d}) (by simpa)
    rwa [card_singleton,union_comm A,← insert_eq] at hl
  obtain ⟨Z,hZ,hc⟩ := parts_extension hall (insert d A)
  have hn : ¬ Connected G (A ∪ Z) := fun h => by
    have := parts_completion hall h
    omega
  obtain ⟨F,hF,hs⟩ := fee_attained (X := H) (w := w) hall
  obtain ⟨e,he,_,he',hu'⟩ := transfer_edge ha hF hZ hn
  have hprice : w d ≤ w e := by
    by_contra! h
    have heA : e ∈ A := mem_filter.mpr ⟨mem_univ _,hf e h⟩
    apply hn
    exact connected_mono hu' (by simp [heA])
  rw [hs,← sum_erase_add _ _ he]
  exact add_le_add (fee_le hall he') hprice

theorem SparseLevels.singleton_fee (h : SparseLevels G w) (hall : Connected G univ)
    (hw : ∀ a, 0 ≤ w a) (d : E) : fee G w {d} + w d = fee G w ∅ := by
  rcases (hw d).eq_or_lt with hz|hp
  · have hu := fee_purchase hall hw ∅ {d}
    rw [← hz,add_zero]
    refine le_antisymm (fee_of_links hall fun _ _ a ha => by simp at ha) ?_
    simpa [← hz] using hu
  obtain ⟨f,hd,hf⟩ := h.cut hp
  simpa only [insert_empty_eq] using fee_cut_saving (H := ∅) hall hw f hd (by simp) hf

/-- One distribution gives a bound at each price level. -/
theorem SparseLevels.tree_rank_bound (h : SparseLevels G w) (hall : Connected G univ)
    (hq : q ∈ stdSimplex ℝ J) (hT : Connected G (insert d T))
    {A B : Finset E} (hA : insert d T ⊆ A) (hU : Connected G (A \ insert d T))
    (hy : ∀ a ∈ A, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ T \ B then 1/2 else 2/3)
    {t : ℝ} (ht : 0 ≤ t) {P : Finset E} (hp : ∀ a, a ∈ P ↔ t < w a) :
    6 * (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) +
      (if d ∈ P then 3 else 0) ≤ 5 * (repairRank G ∅ P : ℝ) +
        repairRank G (insert d (T \ B)) P := by
  have h₁ := tree_fee_bound hall (w := fun _ => 1) (fun _ => zero_le_one) hq hT hA hU hy Pᶜ
  have he : (insert d Pᶜ ∪ (T \ B)) = Pᶜ ∪ insert d (T \ B) := by
    rw [insert_union,union_insert]
  rw [he] at h₁
  simp only [repairRank_eq_fee hall,empty_union,union_empty,union_comm _ Pᶜ]
  by_cases hd : d ∈ P
  · obtain ⟨f,hf,h'⟩ := h.cut (ht.trans_lt ((hp d).mp hd))
    have hh (e) (he : e ∈ Pᶜ) : f (G e).1 = f (G e).2 :=
      h' e ((not_lt.mp (mt (hp e).mpr (mem_compl.mp he))).trans_lt ((hp d).mp hd))
    have h₂ := fee_cut_saving hall (w := fun _ => 1) (fun _ => zero_le_one) f hf hh (by simp)
    rw [if_pos hd]
    dsimp only at h₂
    linarith only [h₁,h₂]
  rw [if_neg hd]
  rw [insert_eq_of_mem (mem_compl.mpr hd)] at h₁
  linarith

#print axioms SparseLevels.singleton_fee
#print axioms SparseLevels.tree_rank_bound
end
end RailBridge.Paired
