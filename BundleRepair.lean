import RepairLaw
import Mathlib.Algebra.BigOperators.Fin

/-!
# One connector per side for two spanning orders

Two complementary edge sets each span. For each set, split its
edges between two choices. The four unions together have no
more deficit than the empty graph, even after any contraction.

Use these four choices twice and add four connected rows. The
integral repair theorem then permits one repair per edge.
-/

namespace RailBridge.Bundle

open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}

private theorem rank_free (ha : Connected g univ) (D A P : Finset E) :
    repairRank g (D ∪ A) P = repairRank g D (P \ A) := by
  have h : D ∪ A ∪ Pᶜ = D ∪ (P \ A)ᶜ := by
    ext e
    simp only [mem_union, mem_compl, mem_sdiff]
    tauto
  apply Nat.cast_injective (R := ℝ)
  rw [repairRank_eq_fee ha, repairRank_eq_fee ha, h]

private theorem two_choices (D P : Finset E) {A : Bool → Finset E}
    (hc : Connected g (A true ∪ A false)) :
    (∑ i, repairRank g (D ∪ A i) P) ≤ repairRank g D P := by
  have ha := connected_mono hc (subset_univ _)
  rw [Fintype.sum_bool,rank_free ha,rank_free ha]
  apply (repairRank_supermodular ha D (P \ A true) (P \ A false)).trans
  have h : repairRank g D ((P \ A true) ∩ (P \ A false)) = 0 := by
    apply (repairRank_eq_zero_iff ha _ _).mpr
    apply connected_mono hc
    intro e he
    simp only [mem_union,mem_compl,mem_inter,mem_sdiff] at he ⊢
    tauto
  rw [h,add_zero]
  exact repairRank_mono ha _ (union_subset sdiff_subset sdiff_subset)

/-- This bound also holds if the two orders have common edges. -/
theorem four_choices (P : Finset E) {A B : Bool → Finset E}
    (ha : Connected g (A true ∪ A false)) (hb : Connected g (B true ∪ B false)) :
    (∑ i : Bool × Bool, repairRank g (A i.1 ∪ B i.2) P) ≤ repairRank g ∅ P := by
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => two_choices (A i) P hb).trans
  simpa using two_choices ∅ P ha

/-- Row zero gives a connected set for either orientation. In each
of rows one and two, both coordinates vary independently. -/
theorem pack {L : Finset E} (ha : Connected g L) (hb : Connected g Lᶜ)
    {F : Fin 3 × Bool × Bool → Finset E} (hc : ∀ i, Connected g (F (0,i)))
    (h : ∀ j, j ≠ 0 → ∃ A B : Bool → Finset E, A true ∪ A false = L ∧
      B true ∪ B false = Lᶜ ∧ ∀ i : Bool × Bool, F (j,i) = A i.1 ∪ B i.2) :
    ∃ D : Fin 3 × Bool × Bool → Finset E, (∀ i, Connected g (F i ∪ D i)) ∧
      ∀ e, copies D e ≤ 1 := by
  have hu := connected_mono ha (subset_univ _)
  apply repair_pack (g := fun _ => g) (b := fun _ => 1) (fun _ => hu)
  intro P
  have hz : ∑ i, repairRank g (F (0,i)) P = 0 :=
    sum_eq_zero fun i _ => (repairRank_eq_zero_iff hu _ _).mpr
      (connected_mono (hc i) subset_union_left)
  have hs (j) (hj : j ≠ 0) :
      (∑ i, repairRank g (F (j,i)) P) ≤ repairRank g ∅ P := by
    obtain ⟨A,B,hA,hB,he⟩ := h j hj
    simp_rw [he]
    exact four_choices P (hA.symm ▸ ha) (hB.symm ▸ hb)
  have h₁ := repair_rank_le hu (s := ∅) (F := L) (by simpa using ha) P
  have h₂ := repair_rank_le hu (s := ∅) (F := Lᶜ) (by simpa using hb) P
  have he : (L ∩ P).card + (Lᶜ ∩ P).card = P.card := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right, union_compl, univ_inter]
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,hz,sum_const,smul_eq_mul,mul_one]
  have := hs 1 (by decide)
  have := hs 2 (by decide)
  omega

#print axioms four_choices
#print axioms pack

end
end RailBridge.Bundle
