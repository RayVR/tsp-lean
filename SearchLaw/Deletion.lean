import PairFrequencies

/-!
# Delete one specified edge before the parity correction

The graph of vertex halves has minimum cut three. Deletion of a specified edge could
give a cut of size two at one of its ends. Add one more connector at each end.
The new graph has minimum cut three again.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E} {t : E}

/-- Replace t with a second connector at its first end. Add one at its other end. -/
def without_link (g : E → V × V) (M : V → Finset E) (t : E) :
    (E ⊕ V) ⊕ Unit → (V × Bool) × (V × Bool)
  | .inl e => if e = .inl t then halves g M (.inr (g t).1) else halves g M e
  | .inr _ => halves g M (.inr (g t).2)

omit [Fintype V] [Fintype E] in
theorem without_link_loopless (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∀ e, (without_link g M t e).1 ≠ (without_link g M t e).2 := by
  rintro (e | _)
  · rw [without_link]
    split <;> apply halves_loopless hl
  exact halves_loopless hl _ _

private theorem without_link_cut (f : V × Bool → Bool) :
    let cost (e) := jump (f (halves g M e).1) (f (halves g M e).2)
    boundary (without_link g M t) f + cost (.inl t) =
      boundary (halves g M) f + cost (.inr (g t).1) + cost (.inr (g t).2) := by
  intro cost
  rw [boundary,Fintype.sum_sum_type,boundary]
  simp only [Fintype.sum_unique]
  have hp (e : E ⊕ V) :
      jump (f (without_link g M t (.inl e)).1) (f (without_link g M t (.inl e)).2)
          + (if e = .inl t then cost (.inl t) else 0) =
        cost e + (if e = .inl t then cost (.inr (g t).1) else 0) := by
    by_cases h : e = .inl t
    · subst e
      simp [without_link,cost,add_comm]
    simp [without_link,h,cost]
  have hs := sum_congr (s₁ := univ) rfl fun e _ => hp e
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _)] at hs
  simp only [mem_univ,ite_true] at hs
  change (_ + cost (.inr (g t).2)) + _ = (∑ e, cost e) + _ + _
  omega

omit [DecidableEq V] in
private theorem connector_count (g : E → V × V) (M : V → Finset E)
    (t : E) (f : V × Bool → Bool) :
    jump (f (halves g M (.inl t)).1) (f (halves g M (.inl t)).2) +
      (univ.filter fun v => f (v,false) ≠ f (v,true)).card ≤ boundary (halves g M) f := by
  rw [boundary,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact single_le_sum (f := fun e => jump (f (halves g M (.inl e)).1)
      (f (halves g M (.inl e)).2)) (fun i _ => Nat.zero_le _) (mem_univ t)
  simp only [card_filter,halves,jump,ite_not]
  exact le_rfl

/-- A cut of three edges through t splits at least one of the two ends of t. -/
theorem halves_tight_edge (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (t : E)
    (f : V × Bool → Bool) (ht : f (halves g M (.inl t)).1 ≠ f (halves g M (.inl t)).2)
    (hc : boundary (halves g M) f = 3) :
    f ((g t).1,false) ≠ f ((g t).1,true) ∨ f ((g t).2,false) ≠ f ((g t).2,true) := by
  by_contra! hx
  let a := (g t).1
  let b := (g t).2
  have hab : a ≠ b := hl t
  have ha (j : Bool) : f (a,j) = f (a,false) := by cases j; rfl; exact hx.1.symm
  have hb (j : Bool) : f (b,j) = f (b,false) := by cases j; rfl; exact hx.2.symm
  have hd : f (a,false) ≠ f (b,false) := by
    change f (a,_) ≠ f (b,_) at ht
    rwa [ha,hb] at ht
  let D := univ.filter fun v => f (v,false) ≠ f (v,true)
  have hD : D.card ≤ 2 := by
    have he := connector_count g M t f
    rw [jump,if_neg ht,hc] at he
    unfold D
    omega
  have small (p : V → Bool) : boundary g (fun v => f (v,p v)) ≤ 3 + D.card :=
    (halves_compare hg hl hm f p).trans (Nat.add_le_add_right hc.le _)
  have hne : D.Nonempty := by
    have h := hg.cuts (fun v => f (v,false)) ⟨a,b,hd⟩
    have hh := small (fun _ => false)
    rw [← card_pos]
    omega
  obtain ⟨u,hu⟩ := hne
  have hud := (mem_filter.mp hu).2
  have hua : u ≠ a := by rintro rfl; exact hud hx.1
  have hub : u ≠ b := by rintro rfl; exact hud hx.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (({a,b,u} : Finset V)ᶜ).card by
    rw [card_compl,card_insert_of_not_mem (by simp [hab,hua.symm]),card_pair hub.symm]
    omega)
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hv
  obtain ⟨i,hi⟩ : ∃ i, f (u,i) ≠ f (v,false) := by
    by_cases h : f (u,false) = f (v,false)
    · exact ⟨true,fun h' => hud (h.trans h'.symm)⟩
    exact ⟨false,h⟩
  let p (w : V) := if w = u then i else false
  have hbig := six_of_pairs h6 (fun w => f (w,p w)) a u b v
    (by simpa only [ha,hb] using hd) (by simpa [p,hv.2.2] using hi)
    (by simp [disjoint_insert_left,hab.symm,hv.1,hub.symm,hv.2.2]) hua.symm (Ne.symm hv.2.1)
  have := small p
  omega

/-- The cut bound after deletion of one edge and duplication of the two connectors. -/
theorem without_link_three (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (t : E)
    (f : V × Bool → Bool) (hf : PathSubtour.Nonconstant f) :
    3 ≤ boundary (without_link g M t) f := by
  have h := halves_three hg hl h6 hn hm f hf
  have hc := without_link_cut (g := g) (M := M) (t := t) f
  dsimp only at hc
  by_cases ht : f (halves g M (.inl t)).1 = f (halves g M (.inl t)).2
  · rw [jump,if_pos ht] at hc
    omega
  rw [jump,if_neg ht] at hc
  by_contra! hb
  have he : boundary (halves g M) f = 3 := by omega
  simp only [halves,jump] at hc
  rcases halves_tight_edge hg hl h6 hn hm t f ht he with h'|h' <;>
    rw [if_neg h'] at hc <;> omega

#print axioms without_link_three

end
end RailBridge.Paired
