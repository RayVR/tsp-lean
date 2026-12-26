import MatchingCuts.Slack

/-!
# Reserve heads in all children

The assignment for the full set of edges also satisfies Hall's
inequality on each subset of the assigned edges. Delete a set of
ports to obtain the lower bound for the number of heads there.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

omit [Fintype V] in
private theorem assigned_fits {q : Finset V → ℕ → Finset E} (hx : 5 ≤ X.card)
    (hc : F.card = 2 * X.card) (hh : ∀ Z ⊆ F, Z.card ≤ used (permits g q) Z X) :
    Fits (border g X) (F ∩ border g X) (q X) := by
  intro Z hz
  rw [inter_assoc,inter_eq_right.mpr hz]
  have h := hh (F \ Z) sdiff_subset
  have h' := available_le (g := g) (q := q) hx (show Disjoint Z (F \ Z) from sdiff_disjoint.symm)
  have := card_sdiff_add_card_inter F Z
  omega

theorem assign_reserved (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) (ht : Mixed g z C T)
    (P : Finpartition C) (hp : ∀ X ∈ P.parts, X.card = 1 ∨ Direct g C X) :
    ∃ L : Finset V → Finset E, P.parts.biUnion L = inside g C ∪ T ∧
      (P.parts : Set (Finset V)).PairwiseDisjoint L ∧
      ∀ X ∈ P.parts, L X ⊆ contacts g X ∧ (L X).card = 2 * X.card ∧
        (X.card = 1 ∨ X ⊂ C ∧ Major g X ∧ Protected g z X (L X ∩ border g X)) := by
  have hn : (inside g C ∪ T).card = 2 * C.card := by
    rw [card_union_of_disjoint ((border_disjoint g C).mono_right ht.1)]
    have := paid_counts hg hl C
    have := hc.2.2
    have := ht.2.1
    omega
  have choice (X) : ∃ q, Direct g C X →
      Room (border g X) (traceOn g C X) q ∧
      ∀ U : Finset E, U ⊆ border g X → U.card = 5 → Fits (border g X) U q →
        Protected g z X U := by
    by_cases h : Direct g C X
    · obtain ⟨q,hq⟩ := direct_reservation hl hw hm h.2.1 z C
      exact ⟨q,fun _ => hq⟩
    exact ⟨fun _ => ∅,fun hd => (h hd).elim⟩
  choose q hq using choice
  have h (X) (hx : X ∈ P.parts) :
      X.card = 1 ∨ Direct g C X ∧ Room (border g X) (traceOn g C X) (q X) :=
    (hp X hx).imp_right fun hd => ⟨hd,(hq X hd).1⟩
  obtain ⟨L,hu,hd,hL⟩ := assign_slots P hn (a := permits g q)
    (fun _ _ _ ha => ha.1) (fun _ hf => reserved_hall hg hl hw hm hc ht.1 ht.2.1 P h hf)
  refine ⟨L,hu,hd,fun X hx => ?_⟩
  obtain ⟨hi,hs,he,hh⟩ := hL X hx
  refine ⟨hs,he,(hp X hx).imp_right fun h' => ⟨h'.1,h'.2.1,?_⟩⟩
  exact (hq X h').2 _ inter_subset_right
    (assigned_count hg hl hi hs he h'.2.1.2.2) (assigned_fits h'.2.1.1 he hh)

#print axioms assign_reserved

end
end RailBridge.Paired.Ten
