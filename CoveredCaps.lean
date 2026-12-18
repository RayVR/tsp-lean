import LocalFee
import CapReplace

/-!
# Successive connections of cap cycles

Start with the edges of a free set. Add a union of cap cycles if it
has four edges that each connect all new cuts. The other cycles
can use these connections in subsequent steps.
-/

namespace RailBridge

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A certificate that the cycles added to `T` cost at most two thirds. -/
inductive CoveredCaps (C : Equiv.Perm (I × Bool)) (T : Finset (I × Bool)) :
    Finset (I × Bool) → Prop
  | start : CoveredCaps C T T
  | add {A : Finset (I × Bool)} (prev : CoveredCaps C T A)
      (X U : Finset (I × Bool)) (hd : Disjoint A X)
      (hc : ∀ j, j ∈ X ↔ C j ∈ X) (hu : U ⊆ X) (h4 : 4 ≤ U.card)
      (hlink : ∀ g : I → Bool, (∀ j ∈ A, g j.1 = g (C j).1) →
        (∃ j ∈ X, g j.1 ≠ g (C j).1) → ∀ j ∈ U, g j.1 ≠ g (C j).1) :
      CoveredCaps C T (A ∪ X)

variable {C : Equiv.Perm (I × Bool)} {T A : Finset (I × Bool)}

omit [Fintype I] in
theorem CoveredCaps.subset (h : CoveredCaps C T A) : T ⊆ A := by
  induction h with
  | start => exact Subset.rfl
  | add _ _ _ _ _ _ _ _ ih => exact ih.trans subset_union_left

/-- The proof keeps the parity at each port. Subsequent repairs can use all edges of `A` for free. -/
theorem CoveredCaps.cost (h : CoveredCaps C T A)
    (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hall : Connected (fun j : I × Bool => (j.1, (C j).1)) univ)
    (P : Finset (I × Bool)) :
    let tag := fun j : I × Bool => (j.1, (C j).1)
    ∃ Q : Finset (I × Bool),
      (∀ j, (portDegree C Q j : ZMod 2) = (portDegree C P j : ZMod 2)) ∧
      (∑ j ∈ Q \ T, w j) + 2 * fee tag w (Q ∪ T) ≤
        (∑ j ∈ P \ A, w j) + 2 / 3 * (∑ j ∈ A \ T, w j) + 2 * fee tag w (P ∪ A) := by
  intro tag
  induction h generalizing P with
  | start => exact ⟨P, fun _ => rfl, by simp⟩
  | @add A prev X U hd hc hu h4 hlink ih =>
    let B := A ∪ (P \ X)
    obtain ⟨Y, hy, hcost⟩ := local_fee tag w hw hall B X U hu h4
      (fun g hg => hlink g (fun j hj => hg j (mem_union_left _ hj))) (P ∩ X) inter_subset_right
    have hY : Y ⊆ X := by
      rcases mem_insert.mp hy with h | h
      · rw [h]
        exact inter_subset_right
      · rw [mem_singleton.mp h]
        exact sdiff_subset
    let W := (P \ X) ∪ Y
    obtain ⟨Q, hQ, hq⟩ := ih W
    refine ⟨Q, fun j => (hQ j).trans (replace_parity C P X Y hc hy j), ?_⟩
    have hby : B ∪ Y = W ∪ A := by simp [B, W, union_assoc, union_left_comm, union_comm]
    have hbx : B ∪ X = P ∪ (A ∪ X) := by
      ext j
      simp only [B, mem_union, mem_sdiff]
      tauto
    rw [hby, hbx] at hcost
    have hdy : Disjoint (P \ (A ∪ X)) Y := by
      exact disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp hj).2 (mem_union_right _ (hY hk))
    have he : W \ A = (P \ (A ∪ X)) ∪ Y := by
      ext j
      have hyA : j ∈ Y → j ∉ A := fun hj ha => disjoint_left.mp hd ha (hY hj)
      simp only [W, mem_sdiff, mem_union]
      tauto
    have hax : (A ∪ X) \ T = (A \ T) ∪ X := by
      ext j
      have hx : j ∈ X → j ∉ T := fun hj ht => disjoint_left.mp hd (prev.subset ht) hj
      simp only [mem_sdiff, mem_union]
      tauto
    rw [he, sum_union hdy] at hq
    rw [hax, sum_union (hd.mono_left (show A \ T ⊆ A from sdiff_subset))]
    linarith only [hq, hcost]

#print axioms CoveredCaps.cost

end RailBridge
