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

variable {E V K : Type} [DecidableEq E] {k : ℕ}

/-- A sufficient rule for labels that can coexist with arbitrary
external groups. Only sets in the same pair need a common count. -/
def SlotRule (R : (E → Fin k) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J × Bool → Finset E),
    (∀ i, (A i).card ≤ k) ∧ (∀ i j, ∀ e ∈ A i, e ∈ A j → i = j) ∧
    ∀ c, (∀ i, Set.InjOn c (A i)) →
      (∀ j, k ≤ (A (j,false)).card + (A (j,true)).card →
        (A (j,false) ∪ A (j,true)).image c = univ) → R c

variable {R T : (E → Fin k) → Prop} {M : Finset E}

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

theorem SlotRule.one (hm : M.card ≤ k)
    (h : ∀ z : E → Fin k, Set.InjOn z M → R z) : SlotRule R :=
  ⟨Unit,inferInstance,fun i => if i.2 then ∅ else M,
    by rintro ⟨_,b⟩; cases b <;> simp [hm],
    disjoint_pair (disjoint_empty_right _),fun z hz _ => h z (hz ((),false))⟩

theorem SlotRule.mono (H : SlotRule R) (h : ∀ z, R z → T z) : SlotRule T := by
  obtain ⟨J,hJ,A,ha,hd,hc⟩ := H
  exact ⟨J,hJ,A,ha,hd,fun c hu hv => h c (hc c hu hv)⟩

variable [Fintype E] {Z : K → Finset E}

theorem SlotRule.simultaneous (H : SlotRule R) (hk : 0 < k)
    (hz : ∀ j, (Z j).card ≤ k) (he : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ c, R c ∧ ∀ j, Set.InjOn c (Z j) := by
  classical
  obtain ⟨J,hJ,A,ha,hd,hc⟩ := H
  obtain ⟨c,hi,hz',hs⟩ := fill_slots hk ha hz hd he
  exact ⟨c,hc c hi hs,hz'⟩

/-- Each piece with at most k+1 marks and k edge-disjoint spanning
trees can use this rule. All specified labels extend simultaneously. -/
theorem slot_connected {g : E → V × V} {p : E → Fin k}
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
  refine ⟨Unit,inferInstance,fun i => if i.2 then B else A,?_,disjoint_pair hd,?_⟩
  · rintro ⟨_,b⟩
    cases b <;> simp [ha,hb]
  intro c hc hu
  refine repeat_extend hd he ht (hc ((),false)) (hc ((),true)) (hu () ?_)
  rw [card_union_of_disjoint hd] at h
  exact (lt_of_not_ge h).le

#print axioms slot_connected
#print axioms SlotRule.simultaneous

end
end RailBridge.Precolor
