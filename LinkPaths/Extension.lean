import LinkPaths.CutCounts
import RootCutLevels

/-!
# Extend prescribed colors to connected spanning classes

The cut test counts each color on the prescribed exits once.
Vertex charges with a small total can cover local shortfalls.
The integral repair theorem assigns the unmarked edges.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {M : Finset E} {c : E → I}

private theorem connected [Nonempty I]
    (q : V → ℕ) (hq : ∑ v, q v ≤ 2 * Fintype.card I)
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ width g M c S + ∑ v ∈ S, q v) :
    Connected g univ := by
  intro f hf v w
  by_contra h
  let S := univ.filter fun x => f x = f v
  have hv : v ∈ S := by simp [S]
  have hu : w ∈ Sᶜ := by simp [S,Ne.symm h]
  have hh : border g S = ∅ := by
    ext e
    simp [S,hf e (mem_univ _)]
  have h₁ := hw S ⟨v,hv⟩ (fun he => mem_compl.mp hu (he.symm ▸ mem_univ _))
  have h₂ := hw Sᶜ ⟨w,hu⟩ (fun he => mem_compl.mp (he.symm ▸ mem_univ _) hv)
  simp only [width,seen,border_compl,hh,empty_sdiff,empty_inter,image_empty,
    card_empty,zero_add] at h₁ h₂
  have := sum_add_sum_compl S q
  have := Fintype.card_pos (α := I)
  omega

omit [Fintype V] [DecidableEq V] in
theorem assign (Y : I → Finset E)
    (hy : ∀ i, Connected g ((M.filter fun e => c e = i) ∪ Y i))
    (hb : ∀ e, copies Y e ≤ if e ∈ M then 0 else 1) :
    ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  classical
  have h (e) : ∃ i, (e ∈ M → i = c e) ∧ ∀ j, e ∈ Y j → i = j := by
    by_cases he : ∃ i, e ∈ Y i
    · obtain ⟨i,hi⟩ := he
      have hh := hb e
      rw [copies,← card_filter] at hh
      have hp : 0 < (univ.filter fun j => e ∈ Y j).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      by_cases hm : e ∈ M
      · rw [if_pos hm] at hh
        omega
      rw [if_neg hm] at hh
      exact ⟨i,fun h => (hm h).elim,fun j hj => card_le_one.mp hh i
        (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
    exact ⟨c e,fun _ => rfl,fun j hj => (he ⟨_,hj⟩).elim⟩
  choose p hm hh using h
  refine ⟨p,hm,fun i => connected_mono (hy i) ?_⟩
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp he with he|he
  · obtain ⟨he,hi⟩ := mem_filter.mp he
    exact (hm _ he).trans hi
  exact hh _ _ he

/-- Complete a prescribed color assignment on M.
Each color class must connect all vertices. Each cut counts the
unmarked exits and the distinct prescribed colors on that cut. -/
theorem extend [Nonempty I]
    (q : V → ℕ) (hq : ∑ v, q v ≤ 2 * Fintype.card I)
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ width g M c S + ∑ v ∈ S, q v) :
    ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  rcases isEmpty_or_nonempty V with hV|hV
  · exact ⟨c,fun _ _ => rfl,fun _ _ _ v => isEmptyElim v⟩
  let S i := M.filter fun e => c e = i
  let b e : ℕ := if e ∈ M then 0 else 1
  obtain ⟨Y,hy,hb⟩ := (repair_counts_iff (g := fun _ => g) (S := S) (b := b)
    (fun _ => connected q hq hw)).mp (by
      intro P f hf
      have hm (e) (he : e ∈ M) : f (c e) (g e).1 = f (c e) (g e).2 :=
        hf _ _ (Or.inl (mem_filter.mpr ⟨he,rfl⟩))
      have hp (e) (he : e ∉ P) : (fun i => f i (g e).1) = fun i => f i (g e).2 :=
        funext fun i => hf i e (Or.inr he)
      have h := demand q hq hw P (fun v i => f i v) hm hp
      have heq : (P \ M).card = ∑ e ∈ P, b e := by
        rw [show P \ M = P.filter fun e => e ∉ M by ext; simp,card_filter]
        simp [b]
      exact h.trans heq.le)
  exact assign Y hy hb

#print axioms extend

/-- On a graph of minimum cut 2k, any prescription works if the
unmarked edges alone retain minimum cut 2k−1. -/
theorem residual [Nonempty I] (M : Finset E) (c : E → I)
    (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S).card)
    (hr : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S \ M).card + 1) :
    ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  apply extend (fun _ => 0) (by simp)
  intro S hs hn
  rw [sum_const_zero,add_zero,width]
  rcases ((border g S) ∩ M).eq_empty_or_nonempty with he|he
  · have hh := card_sdiff_add_card_inter (border g S) M
    rw [he,card_empty,add_zero] at hh
    rw [hh]
    exact (hk S hs hn).trans (Nat.le_add_right _ _)
  exact (hr S hs hn).trans (Nat.add_le_add_left (card_pos.mpr (he.image c)) _)

#print axioms residual

end
end RailBridge.Precolor
