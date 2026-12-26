import MatchingCuts.Crossing

/-!
# A unique partition of the ten outer ports

A proper subshore can use at most five ports of the larger shore.
At equality the complementary subshore has the other five.
All equalities give the same unordered partition.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

def Half (g : E → V × V) (C A : Finset V) :=
  A ⊂ C ∧ Major g A ∧ (traceOn g C A).card = 5

def Protected (g : E → V × V) (z : V → Bool) (C : Finset V) (T : Finset E) :=
  Mixed g z C T ∧ ∀ A, Half g C A → T ≠ traceOn g C A

omit [Fintype V] in
theorem trace_sub (g : E → V × V) (C A : Finset V) :
    traceOn g C A ⊆ border g C := inter_subset_right

omit [Fintype V] in
theorem trace_self (g : E → V × V) (C : Finset V) :
    traceOn g C C = border g C := inter_self _

omit [Fintype V] in
theorem inner_edges (g : E → V × V) (ha : A ⊆ C) :
    border g (C \ A) \ border g C = border g A \ border g C := by
  ext e
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ C := fun h => ha h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ C := fun h => ha h
  simp only [mem_border,mem_sdiff]
  tauto

theorem Half.other (h : Half g C A)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) : Half g C (C \ A) := by
  have h₁ := gap_size hl hw hm hc h.2.1 h.1.2
  have hn : ¬ C ⊆ C \ A := by
    obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 5).trans_le h.2.1.1)
    exact fun h' => (mem_sdiff.mp (h' (h.1.1 hv))).2 hv
  have h₂ := border_difference g h.1.1
  have h₃ : (border g A ∩ border g C).card = 5 := h.2.2
  rw [inter_comm,h.2.1.2.2,hc.2.2,h₃] at h₂
  refine ⟨⟨sdiff_subset,hn⟩,⟨h₁,hc.2.1.trans (card_le_card (other_subset sdiff_subset)),by omega⟩,?_⟩
  rw [trace_diff g h.1.1,card_sdiff (trace_sub _ _ _),hc.2.2,h.2.2]

theorem Half.unique (h : Half g C A) (h' : Half g C B)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) :
    traceOn g C B = traceOn g C A ∨ traceOn g C B = border g C \ traceOn g C A := by
  by_cases hba : B ⊆ A
  · exact .inl (eq_of_subset_of_card_le (trace_mono g hba h.1.1) (by rw [h.2.2,h'.2.2]))
  by_cases hab : A ⊆ B
  · exact .inl (eq_of_subset_of_card_le (trace_mono g hab h'.1.1) (by rw [h.2.2,h'.2.2])).symm
  have hd : Disjoint (traceOn g C A) (traceOn g C B) := by
    by_cases hdis : Disjoint A B
    · exact trace_disjoint g h.1.1 h'.1.1 hdis
    have ho := hc.2.1.trans (card_le_card (other_subset (union_subset h.1.1 h'.1.1)))
    have hh := crossing hl hw hm h.2.1 h'.2.1 hdis hab hba ho
    exact hh.2.2.2.2.mono inter_subset_left inter_subset_left
  refine .inr (eq_of_subset_of_card_le ?_ ?_)
  · exact fun _ hv => mem_sdiff.mpr ⟨trace_sub _ _ _ hv,disjoint_left.mp hd.symm hv⟩
  rw [card_sdiff (trace_sub _ _ _),hc.2.2,h.2.2,h'.2.2]

omit [Fintype V] in
theorem flip_ports (g : E → V × V) (z : V → Bool) (A : Finset V) (b : Bool) :
    border g A \ ports g z A b = ports g z A (!b) := by
  ext e
  simp only [mem_sdiff,ports,mem_filter]
  cases shade g z A e <;> cases b <;> simp

/-- Avoid these two partitions. Each side of either can be forbidden as an
incoming set. A redundant partition is harmless. -/
theorem two_partitions (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g)
    (hm : MatchingCuts g) (hc : Major g C) (z : V → Bool) :
    ∃ P Q : Finset E, P ⊆ border g C ∧ P.card = 5 ∧ Q ⊆ border g C ∧ Q.card = 5 ∧
      ∀ T : Finset E, T ⊆ border g C → T.card = 5 →
      T ≠ P → T ≠ border g C \ P → T ≠ Q → T ≠ border g C \ Q → Protected g z C T := by
  obtain ⟨R,hr,hr'⟩ := exists_subset_card_eq (show 5 ≤ (border g C).card by rw [hc.2.2]; decide)
  obtain ⟨P,hp,hp',hs⟩ : ∃ P, P ⊆ border g C ∧ P.card = 5 ∧
      ∀ b, (ports g z C b).card = 5 → ports g z C b = P ∨ ports g z C b = border g C \ P := by
    by_cases h : ∃ b, (ports g z C b).card = 5
    · obtain ⟨b,hb⟩ := h
      refine ⟨ports g z C b,filter_subset _ _,hb,fun a _ => ?_⟩
      rw [flip_ports]
      cases a <;> cases b <;> simp
    exact ⟨R,hr,hr',fun b hb => (h ⟨b,hb⟩).elim⟩
  obtain ⟨Q,hq,hq',ht⟩ : ∃ Q, Q ⊆ border g C ∧ Q.card = 5 ∧
      ∀ A, Half g C A → traceOn g C A = Q ∨ traceOn g C A = border g C \ Q := by
    by_cases h : ∃ A, Half g C A
    · obtain ⟨A,ha⟩ := h
      exact ⟨_,trace_sub _ _ _,ha.2.2,fun _ hb => ha.unique hb hl hw hm hc⟩
    exact ⟨R,hr,hr',fun A ha => (h ⟨A,ha⟩).elim⟩
  refine ⟨P,Q,hp,hp',hq,hq',?_⟩
  intro T hT hT' h₁ h₂ h₃ h₄
  constructor
  · refine ⟨hT,hT',fun b hb => ?_⟩
    exact (hs b (hb ▸ hT')).elim (fun h => h₁ (hb.trans h)) (fun h => h₂ (hb.trans h))
  intro A ha he
  exact (ht A ha).elim (fun h => h₃ (he.trans h)) (fun h => h₄ (he.trans h))

#print axioms two_partitions

end
end RailBridge.Paired.Ten
