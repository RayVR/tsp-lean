import BinaryAvoidance
import FreeSpan
import JointFee

/-!
# Ingleton's inequality for the price of a connection

A vertex label must be constant on each component of the free graph.
Intersections of label spaces give the four-set inequality for component counts.
The joint connection theorem transfers the bound to arbitrary nonnegative prices.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {G : E → V × V} {w : E → ℝ}

omit [DecidableEq V] [Nonempty V] in
private theorem dimension_ingleton (A B C D : Submodule (ZMod 2) (V → ZMod 2)) :
    let d (S : Submodule (ZMod 2) (V → ZMod 2)) := Module.finrank (ZMod 2) ↥S
    d (A ⊓ B) + d (A ⊓ C) + d (A ⊓ D) + d (B ⊓ C) + d (B ⊓ D) ≤
      d A + d B + d (A ⊓ B ⊓ C) + d (A ⊓ B ⊓ D) + d (C ⊓ D) := by
  dsimp only
  have h (X Y Z : Submodule (ZMod 2) (V → ZMod 2)) :
      Module.finrank (ZMod 2) ↥(X ⊓ Z) + Module.finrank (ZMod 2) ↥(Y ⊓ Z) ≤
        Module.finrank (ZMod 2) ↥((X ⊔ Y) ⊓ Z) + Module.finrank (ZMod 2) ↥(X ⊓ Y ⊓ Z) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_inf_distrib_right]
    exact Nat.add_le_add_right (Submodule.finrank_mono
      (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) _
  have hc := h A B C
  have hd := h A B D
  have he := h C D (A ⊔ B)
  rw [inf_comm C, inf_comm D] at he
  have hf := Submodule.finrank_mono
    (inf_le_right : (C ⊔ D) ⊓ (A ⊔ B) ≤ A ⊔ B)
  have hg := Submodule.finrank_mono
    (inf_le_left : (C ⊓ D) ⊓ (A ⊔ B) ≤ C ⊓ D)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem repair_rank_ingleton (hall : Connected G univ) (P A B C D : Finset E) :
    repairRank G (A ∪ B) P + repairRank G (A ∪ C) P + repairRank G (A ∪ D) P +
        repairRank G (B ∪ C) P + repairRank G (B ∪ D) P ≤
      repairRank G A P + repairRank G B P + repairRank G (A ∪ B ∪ C) P +
        repairRank G (A ∪ B ∪ D) P + repairRank G (C ∪ D) P := by
  obtain ⟨T,hd,_,hu⟩ := Uniform.component_spaces G
  let U (S : Finset E) := T (S ∪ Pᶜ)
  have hv (S L : Finset E) : U S ⊓ U L = U (S ∪ L) := by
    simp only [U,← hu]
    congr 1
    ext
    simp only [mem_union]
    tauto
  have hm (S : Finset E) : Module.finrank (ZMod 2) ↥(U S) = repairRank G S P + 1 :=
    (hd _).trans (Uniform.parts_repair hall S P)
  have h := dimension_ingleton (U A) (U B) (U C) (U D)
  let d (S : Submodule (ZMod 2) (V → ZMod 2)) := Module.finrank (ZMod 2) ↥S
  change d (U A ⊓ U B) + d (U A ⊓ U C) + d (U A ⊓ U D) + d (U B ⊓ U C) +
    d (U B ⊓ U D) ≤ d (U A) + d (U B) + d (U A ⊓ U B ⊓ U C) +
    d (U A ⊓ U B ⊓ U D) + d (U C ⊓ U D) at h
  simp only [hv] at h
  dsimp only [d] at h
  simp only [hm] at h
  omega

/-- Compare two lists of connection costs by the ranks for each set of paid edges. -/
theorem fee_sum_of_rank_le {I : Type} [Fintype I] (hall : Connected G univ)
    (hw : ∀ e, 0 ≤ w e) (L R : I → Finset E)
    (h : ∀ P, (∑ i, repairRank G (L i) P) ≤ ∑ i, repairRank G (R i) P) :
    (∑ i, fee G w (L i)) ≤ ∑ i, fee G w (R i) := by
  choose F hF he using fun i => fee_attained (X := R i) (w := w) hall
  obtain ⟨X,hX,hc⟩ := joint_fee (S := L) (b := fun e => (copies F e : ℝ))
    (fun _ => hall) (fun _ => (zero_le_one : (0:ℝ) ≤ 1)) (by
      intro P a ha
      simp only [one_mul]
      have hr := (sum_le_sum (s := univ) fun i _ =>
        labels_le_repair_rank hall (a i) (ha i)).trans ((h P).trans
          (sum_le_sum fun i _ => repair_rank_le hall (hF i) P))
      rw [← copies_sum] at hr
      exact_mod_cast hr) w hw
  simp only [one_mul] at hc
  refine (sum_le_sum fun i _ => fee_le hall (hX i)).trans (hc.trans_eq ?_)
  simp only [he, copies, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  rw [sum_comm]
  simp [ite_mul,← sum_filter]

theorem fee_ingleton (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (A B C D : Finset E) :
    fee G w (A ∪ B) + fee G w (A ∪ C) + fee G w (A ∪ D) +
        fee G w (B ∪ C) + fee G w (B ∪ D) ≤
      fee G w A + fee G w B + fee G w (A ∪ B ∪ C) + fee G w (A ∪ B ∪ D) + fee G w (C ∪ D) := by
  have h := fee_sum_of_rank_le hall hw ![A ∪ B, A ∪ C, A ∪ D, B ∪ C, B ∪ D]
    ![A, B, A ∪ B ∪ C, A ∪ B ∪ D, C ∪ D] fun P => by
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      exact repair_rank_ingleton hall P A B C D
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
  exact h

#print axioms fee_ingleton

end
end RailBridge.Paired
