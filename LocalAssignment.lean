import OpenAssignment
import TourPermutation

/-!
# A partial assignment with a minimum cycle length

Give the arc from i to j a reward R minus its distance.
Ignore arcs with a nonpositive reward. Each vertex can start
one arc and can end one arc. The only other condition on the
arcs excludes cycles on fewer than s vertices.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

open TourDecomposition SelectedCutTours

variable {V : Type} [Fintype V]

/-- Select arcs with distinct tails and distinct heads.
On the selected tails the successor map has no small closed set. -/
def LocalAssignment (c : V → V → ℝ) (s : ℕ) (R B : ℝ) : Prop :=
  ∃ (P : Finset V) (f : V → V), Set.InjOn f P ∧
    (∀ i ∈ P, c i (f i) < R) ∧
    (∀ T ⊆ P, T.Nonempty → (∀ i ∈ T, f i ∈ T) → s ≤ T.card) ∧
    (Fintype.card V : ℝ) * R - B ≤ ∑ i ∈ P, (R - c i (f i))

variable [DecidableEq V] {c : V → V → ℝ} {s : ℕ} {R B : ℝ}

/-- A tour gives a single cycle with exactly the same price. -/
theorem tour_successor (c : V → V → ℝ) {a : V} {l : List V} (hl : IsTour a l) :
    ∃ σ : Equiv.Perm V, (∀ T : Finset V, T.Nonempty → (∀ i ∈ T, σ i ∈ T) → T = univ) ∧
      (∑ i, c i (σ i)) = pathCost c a l a := by
  classical
  obtain ⟨σ,hσ,hconn,_⟩ := exists_perm_of_isTour a l hl
  refine ⟨σ,?_,?_⟩
  · intro T ht hclosed
    have hmap : T.image σ = T := eq_of_subset_of_card_le
      (image_subset_iff.mpr hclosed) (card_image_of_injective T σ.injective).ge
    have hmem (i) : σ i ∈ T ↔ i ∈ T := by
      conv => lhs; rw [← hmap]
      simp [mem_image,σ.injective.eq_iff]
    have hc := hconn (fun i => decide (i ∈ T)) (fun i => by simp [hmem])
    obtain ⟨i,hi⟩ := ht
    exact eq_univ_of_forall fun j => by simpa [hi] using hc j i
  rw [← sum_arcs_eq_pathCost c a l hl]
  have he : (arcs a l a).toFinset = univ.image fun i => (i,σ i) := by
    ext ⟨i,j⟩
    simp [hσ]
  rw [he,sum_image]
  exact fun _ _ _ _ h => congrArg Prod.fst h

/-- A tour supplies the assignment after removal of the steps
with nonpositive reward. -/
theorem LocalAssignment.of_tour (hs : s ≤ Fintype.card V) {a : V} {l : List V}
    (hl : IsTour a l) (hb : pathCost c a l a ≤ B) : LocalAssignment c s R B := by
  classical
  obtain ⟨σ,hconn,hsum⟩ := tour_successor c hl
  let P := univ.filter fun i => c i (σ i) < R
  refine ⟨P,σ,σ.injective.injOn,fun i hi => (mem_filter.mp hi).2,?_,?_⟩
  · intro T _ ht hc
    rwa [hconn T ht hc,card_univ]
  calc
    _ ≤ ∑ i, (R - c i (σ i)) := by
      rw [sum_sub_distrib,hsum,sum_const,card_univ,nsmul_eq_mul]
      exact sub_le_sub_left hb _
    _ ≤ _ := by
      unfold P
      rw [sum_filter]
      exact sum_le_sum fun i _ => by split <;> linarith

/-- Each vertex pays at most δ for the arcs lost when the cycles open. -/
theorem LocalAssignment.acyclic (h : LocalAssignment c s R B)
    (hc : ∀ i j, 0 ≤ c i j) {δ : ℝ} (hδ : 0 ≤ δ) (hR : R ≤ s * δ) :
    ∃ (Q : Finset V) (f : V → V), Set.InjOn f Q ∧
      (∀ T ⊆ Q, (∀ i ∈ T, f i ∈ T) → T = ∅) ∧
      (Fintype.card V : ℝ) * R - (B + Fintype.card V * δ) ≤ ∑ i ∈ Q, (R - c i (f i)) := by
  obtain ⟨P,f,hi,_,hs,hb⟩ := h
  obtain ⟨Q,hq,hsize,hfree⟩ := open_cycles hs
  have hfee : (∑ i ∈ P \ Q, (R - c i (f i))) ≤ Fintype.card V * δ := calc
    _ ≤ ∑ _i ∈ P \ Q, R := sum_le_sum fun i _ => sub_le_self _ (hc _ _)
    _ = ((P \ Q).card : ℝ) * R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((P \ Q).card : ℝ) * (s * δ) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      have hle : (P \ Q).card * s ≤ Fintype.card V := by
        rw [card_sdiff hq]
        exact hsize.trans (card_le_univ P)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hδ
  rw [← sum_sdiff hq] at hb
  exact ⟨Q,f,hi.mono hq,hfree,by linarith only [hb,hfee]⟩

/-- The fee for each path replaces the missing successor at its end. -/
theorem LocalAssignment.paths [Nonempty V] (h : LocalAssignment c s R B)
    (hc : ∀ i j, 0 ≤ c i j) {δ : ℝ} (hδ : 0 ≤ δ) (hR : R ≤ s * δ) :
    ∃ L : List (List V), (∀ v, v ∈ L.flatten) ∧
      (L.map (listCost c)).sum + L.length * R ≤ B + Fintype.card V * δ := by
  obtain ⟨Q,f,hi,hfree,hb⟩ := h.acyclic hc hδ hR
  obtain ⟨L,hL,hcost⟩ := assignment_paths c R hi hfree
  exact ⟨L,hL,by linarith only [hcost,hb]⟩

#print axioms LocalAssignment.of_tour
#print axioms LocalAssignment.acyclic
#print axioms LocalAssignment.paths

end
end RailBridge.Layers
