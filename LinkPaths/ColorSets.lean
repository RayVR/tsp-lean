import LinkPaths.Split
import LinkPaths.Slots

/-!
# Coordinate the repeated color across pieces

A piece can specify pairs of disjoint sets of size at most k.
The labels in each set must be distinct. The two sets in a pair
must use all k labels if their total size reaches k.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E V : Type} [DecidableEq E] {k : ℕ} {M : Finset E}

omit [DecidableEq E] in
private theorem disjoint_pair {A B : Finset E} (hd : Disjoint A B) :
    let L := fun i : Unit × Bool => if i.2 then B else A
    ∀ i j, ∀ e ∈ L i, e ∈ L j → i = j := by
  dsimp only
  rintro ⟨_,b⟩ ⟨_,d⟩ e hu hv
  cases b <;> cases d
  · rfl
  · exact (disjoint_left.mp hd hu hv).elim
  · exact (disjoint_left.mp hd hv hu).elim
  rfl

/-- Each piece with at most k+1 marks and k edge-disjoint spanning
trees can use this rule. All specified labels extend simultaneously. -/
theorem slot_connected [Fintype E] {g : E → V × V} {p : E → Fin k}
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card ≤ k+1) :
    SlotRule (fun z : E → Fin k => ∃ q : E → Fin k,
      (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ ∀ e ∈ M, q e = z e) := by
  by_cases h : M.card ≤ k
  · exact SlotRule.one h (fun _ hz => refine_marks hp fun _ hu _ hv he => congrArg p (hz hu hv he))
  have he : M.card = Fintype.card (Fin k) + 1 := by rw [Fintype.card_fin]; omega
  obtain ⟨A,B,hM,hd,ha,hb,ht⟩ := repeat_split hp he
  rw [Fintype.card_fin] at ha hb
  subst M
  let L := fun i : Unit × Bool => if i.2 then B else A
  have hs (i) : (L i).card ≤ k := by unfold L; split <;> assumption
  refine (SlotRule.paired hs (disjoint_pair hd)).mono ?_
  rintro c ⟨hc,hu⟩
  refine repeat_extend hd he ht (hc ((),false)) (hc ((),true)) (hu () ?_)
  rw [card_union_of_disjoint hd] at h
  exact (lt_of_not_ge h).le

#print axioms slot_connected

end
end RailBridge.Precolor
