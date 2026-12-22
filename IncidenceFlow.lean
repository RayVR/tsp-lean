import BinaryAvoidance
import FlowBoundary
import RepairLaw

/-!
# Connected binary flows with reserved edges

Four-edge cuts give two disjoint connected spanning edge sets.
A correction in the second set makes the first set and one reserved edge even.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {h : E → V × V}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem connected_of_four_cuts
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b) :
    Connected h univ := by
  intro b hb u v
  by_contra huv
  have hcut := h4 b ⟨u, v, huv⟩
  have hz : boundary h b = 0 := by
    unfold boundary
    apply sum_eq_zero
    intro e _
    simp [jump, hb e (mem_univ e)]
  omega

private theorem reserved_repair_rank
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) (hall : Connected h univ) (P : Finset E) :
    2 * repairRank h ∅ P ≤ ∑ e ∈ P, if e = s ∨ e = t then 0 else 1 := by
  letI : Nonempty V := ⟨(h s).1⟩
  obtain ⟨f, hf, hr⟩ := repair_rank_labels hall ∅ P
  by_cases hm : (univ.image f).card ≤ 1
  · omega
  have hpart := count_crossing_edges h4 P f (fun e he => hf e (by simp [he]))
    (lt_of_not_ge hm)
  let R : Finset E := {s, t}
  have hsum : (∑ e ∈ P, if e = s ∨ e = t then 0 else 1) = (P \ R).card := by
    calc
      (∑ e ∈ P, if e = s ∨ e = t then 0 else 1) =
          (P.filter fun e => ¬ (e = s ∨ e = t)).card := by
            rw [card_filter]
            apply sum_congr rfl
            intro e _
            by_cases he : e = s ∨ e = t <;> simp [he]
      _ = (P \ R).card := by
            congr 1
            ext e
            simp [R]
  have hinter : (P ∩ R).card ≤ 2 := by
    calc
      (P ∩ R).card ≤ R.card := card_le_card inter_subset_right
      _ = 2 := card_pair hst
  have hsplit := card_sdiff_add_card_inter P R
  rw [← hr, hsum]
  omega

/-- Two disjoint connected edge sets do not use the two reserved edges. -/
theorem reserved_trees
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) :
    ∃ W : Bool → Finset E, (∀ i, Connected h (W i)) ∧
      Disjoint (W false) (W true) ∧
      (∀ i, s ∉ W i) ∧ ∀ i, t ∉ W i := by
  let cap : E → ℕ := fun e => if e = s ∨ e = t then 0 else 1
  have hall := connected_of_four_cuts h4
  obtain ⟨W, hW, huse⟩ := repair_pack
    (g := fun _ : Bool => h) (S := fun _ => ∅) (b := cap)
    (fun _ => hall) (fun P => by
      rw [Fintype.sum_bool, ← two_mul]
      exact reserved_repair_rank h4 hst hall P)
  have hconn (i : Bool) : Connected h (W i) := by
    simpa using hW i
  have hs (i : Bool) : s ∉ W i := by
    intro hsi
    have hu := huse s
    rw [Fintype.sum_bool] at hu
    cases i
    · by_cases ho : s ∈ W true <;> simp [cap, hsi, ho] at hu
    · by_cases ho : s ∈ W false <;> simp [cap, hsi, ho] at hu
  have ht (i : Bool) : t ∉ W i := by
    intro hti
    have hu := huse t
    rw [Fintype.sum_bool] at hu
    cases i
    · by_cases ho : t ∈ W true <;> simp [cap, hti, ho] at hu
    · by_cases ho : t ∈ W false <;> simp [cap, hti, ho] at hu
  refine ⟨W, hconn, ?_, hs, ht⟩
  rw [disjoint_left]
  intro e he0 he1
  have hu := huse e
  rw [Fintype.sum_bool] at hu
  simp [he0, he1, cap] at hu
  split at hu <;> omega

/-- Give a connected binary flow with specified values on two distinct edges. -/
theorem incidence_flow
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) :
    ∃ z : E → ZMod 2, Binary.Flow h z ∧ z s = 1 ∧ z t = 0 ∧
      Connected h (univ.filter fun e => z e = 1) := by
  classical
  obtain ⟨W, hW, hdisj, hs, ht⟩ := reserved_trees h4 hst
  let S := insert s (W false)
  let D := (W true)ᶜ
  let q : V → ZMod 2 := fun v =>
    ∑ e ∈ Paired.star h v, if e ∈ S then 1 else 0
  have hconst (u : V → ZMod 2)
      (hu : ∀ e ∈ univ \ D, Binary.diff h u e = 0) : ∀ a b, u a = u b := by
    have hzero : ∀ e ∈ W true, Binary.diff h u e = 0 := by
      intro e he
      apply hu e
      simp [D, he]
    have hbool : ∀ a b, decide (u a = 0) = decide (u b = 0) := by
      apply hW true (fun v => decide (u v = 0))
      intro e he
      have heq : u (h e).1 = u (h e).2 := sub_eq_zero.mp (hzero e he)
      rw [heq]
    intro a b
    have hab := hbool a b
    generalize ha : u a = x at hab ⊢
    generalize hb : u b = y at hab ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  have hdot (u : V → ZMod 2) :
      (∑ v, q v * u v) = ∑ e ∈ S, Binary.diff h u e := by
    unfold q
    rw [Binary.star_boundary]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    simp
  have hq (u : V → ZMod 2)
      (hu : ∀ e ∈ univ \ D, Binary.diff h u e = 0) : ∑ v, q v * u v = 0 := by
    rw [hdot]
    apply sum_eq_zero
    intro e _
    exact sub_eq_zero.mpr (hconst u hu _ _)
  obtain ⟨y, hyD, hy⟩ := Uniform.marked_boundary (g := h) D q hq
  let z : E → ZMod 2 := fun e => (if e ∈ S then 1 else 0) + y e
  have hflow : Binary.Flow h z := by
    intro u
    simp only [z, add_mul, sum_add_distrib]
    have hbase : (∑ e, (if e ∈ S then 1 else 0) * Binary.diff h u e) =
        ∑ e ∈ S, Binary.diff h u e := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      simp
    rw [hbase, hy u, hdot u]
    exact CharTwo.add_self_eq_zero _
  have hsD : s ∈ D := by
    simp [D, hs true]
  have htD : t ∈ D := by
    simp [D, ht true]
  have hzs : z s = 1 := by
    simp [z, S, hyD s hsD]
  have hzt : z t = 0 := by
    have hts : t ∉ S := by simp [S, hst.symm, ht false]
    simp [z, hts, hyD t htD]
  refine ⟨z, hflow, hzs, hzt, connected_mono (hW false) ?_⟩
  intro e he
  have heD : e ∈ D := by
    have hen : e ∉ W true := fun het => Finset.disjoint_left.mp hdisj he het
    simp [D, hen]
  apply mem_filter.mpr
  exact ⟨mem_univ e, by simp [z, S, he, hyD e heD]⟩

#print axioms reserved_trees
#print axioms incidence_flow

end

end RailBridge
