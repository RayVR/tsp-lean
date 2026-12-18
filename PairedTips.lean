import FiveCuts
import SiblingTips

/-!
# A pair that stays on the same side of all other cuts
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B C : Finset V} {P : Multiset (Finset V)} {q : V → ℕ} {D : V → V → ℕ}

private theorem away_pair (U : V → V → V → ℝ) (hP : ∀ S ∈ P, large S)
    (ht : ∀ S ∈ P, (A ⊆ S ∧ B ⊆ S) ∨ (Disjoint A S ∧ Disjoint B S)) :
    ∃ M : Multiset (Finset V), M.card = P.card ∧ totalSpare U M = totalSpare U P ∧
      (∀ S ∈ M, large S) ∧ (∀ S ∈ M, Disjoint A S ∧ Disjoint B S) ∧
      ∀ a b, lengthSum M a b = lengthSum P a b := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0,rfl,rfl,by simp⟩
  | cons S P ih =>
    obtain ⟨M,hc,hs,hl,hd,he⟩ :=
      ih (fun T hT => hP T (by simp [hT])) (fun T hT => ht T (by simp [hT]))
    have hS := hP S (by simp)
    have add (T : Finset V) (hT : large T) (ha : Disjoint A T) (hb : Disjoint B T)
        (hv : spare U T = spare U S) (hw : ∀ i j, across T i j = across S i j) :
        (T ::ₘ M).card = (S ::ₘ P).card ∧ totalSpare U (T ::ₘ M) = totalSpare U (S ::ₘ P) ∧
        (∀ Q ∈ T ::ₘ M, large Q) ∧ (∀ Q ∈ T ::ₘ M, Disjoint A Q ∧ Disjoint B Q) ∧
        ∀ a b, lengthSum (T ::ₘ M) a b = lengthSum (S ::ₘ P) a b := by
      unfold lengthSum at he
      unfold totalSpare at hs
      simp [hc,totalSpare,hv,hs,Multiset.forall_mem_cons,hT,ha,hb,lengthSum,hw,he]
      exact ⟨hl,hd⟩
    rcases ht S (by simp) with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨_,add Sᶜ ⟨hS.2,by simpa using hS.1⟩
        (disjoint_of_subset_left ha disjoint_compl_right)
        (disjoint_of_subset_left hb disjoint_compl_right) (spare_compl U S) (across_compl S)⟩
    exact ⟨_,add S hS ha hb rfl (fun _ _ => rfl)⟩

theorem paired_bound {k : ℕ} (hu : TripleWeights U) (hk3 : 3 ≤ k)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (hA : large A) (hB : large B) (hC : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hP : ∀ S ∈ P, large S)
    (ht : ∀ S ∈ P, (A ⊆ S ∧ B ⊆ S) ∨ (Disjoint A S ∧ Disjoint B S))
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b) :
    3 ≤ weigh U (triError k q D) + spare U A + spare U B + spare U C +
      totalSpare U P + (P.card : ℝ) := by
  obtain ⟨M,hc,hsp,hl,hh,hm⟩ := away_pair U hP ht
  have h := sibling_tips hu hk3 hs he hA hB ha hb hab (P := C ::ₘ M)
    (by simpa only [Multiset.forall_mem_cons] using And.intro (And.intro hac hbc) hh)
    (by simpa only [Multiset.forall_mem_cons] using And.intro hC hl) (by
      intro a b
      rw [hd,← hm]
      simp [lengthSum,add_assoc])
  have hval : totalSpare U (C ::ₘ M) = spare U C + totalSpare U P := by
    rw [← hsp]
    simp [totalSpare]
  rw [hval,Multiset.card_cons,hc,Nat.cast_add,Nat.cast_one] at h
  linarith

#print axioms paired_bound
end
end HalfCuts
