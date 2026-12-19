import JointFee
import PartitionCharge
import PathSubtour

/-!
# Rank bounds from eight crossing edges

An eight-edge cut bound and one-third edge marginals give the exact
one-twelfth partition budget.
-/

namespace CutParityLaw.Triangles

open Finset

noncomputable section

theorem eight_rank {X E V : Type} [Fintype X] [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] [Nonempty V]
    (ends : E → V × V) (S A : X → Finset E) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hA : ∀ e, ∑ x, w x * (if e ∈ A x then (1 : ℝ) else 0) ≤ 1 / 3)
    (a : V → ℕ) (hbudget : ∑ i, a i ≤ 8)
    (h8 : ∀ x (z : V → Bool), PathSubtour.Nonconstant z →
      (∀ e ∈ S x, z (ends e).1 = z (ends e).2) →
      8 ≤ ((A x).filter fun e ↦ z (ends e).1 ≠ z (ends e).2).card +
        ∑ i ∈ univ.filter (fun i => z i = true), a i) :
    RailBridge.PartitionBounds (fun _ : X ↦ ends) S w (fun _ ↦ 1 / 12) := by
  classical
  intro P g hg
  have subtype_filter_card (x : X) (R : E → Prop) [DecidablePred R] :
      ((univ : Finset ↥(A x)).filter fun e : ↥(A x) ↦ R e.1).card =
        ((A x).filter R).card := by
    let F := (univ : Finset ↥(A x)).filter fun e : ↥(A x) ↦ R e.1
    have himage : F.image Subtype.val = (A x).filter R := by
      ext e
      simp [F, and_comm]
    rw [← himage, card_image_of_injective F Subtype.val_injective]
  have hrank (x : X) :
      4 * ((univ.image (g x)).card - 1) ≤
        ((A x).filter fun e ↦ e ∈ P).card := by
    by_cases hcard : (univ.image (g x)).card ≤ 1
    · have hz : (univ.image (g x)).card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
      simp [hz]
    have hpart := RailBridge.partition_edges
      (fun e : ↥(A x) ↦ ends e) (g x) 8 a (by
        intro j hj hother
        obtain ⟨v, _, hv⟩ := mem_image.mp hj
        let z : V → Bool := fun u ↦ decide (g x u = j)
        have hn : PathSubtour.Nonconstant z := by
          obtain ⟨u, hu⟩ := hother
          refine ⟨u, v, ?_⟩
          simp [z, hv, hu]
        have hs : ∀ e ∈ S x, z (ends e).1 = z (ends e).2 := by
          intro e he
          exact congrArg (fun q ↦ decide (q = j)) (hg x e (Or.inl he))
        have hh := h8 x z hn hs
        rw [subtype_filter_card x (fun e ↦ z (ends e).1 ≠ z (ends e).2)]
        simpa only [z,decide_eq_true_eq] using hh) (lt_of_not_ge hcard)
    dsimp only at hpart
    have hcross :
        ((univ : Finset ↥(A x)).filter fun e : ↥(A x) ↦
          g x (ends e.1).1 ≠ g x (ends e.1).2).card ≤
          ((A x).filter fun e ↦ e ∈ P).card := by
      rw [subtype_filter_card x (fun e ↦ g x (ends e).1 ≠ g x (ends e).2)]
      apply card_le_card
      intro e he
      have heA := (mem_filter.mp he).1
      have hdiff := (mem_filter.mp he).2
      have heP : e ∈ P := by
        by_contra hnP
        exact hdiff (hg x e (Or.inr hnP))
      exact mem_filter.mpr ⟨heA, heP⟩
    omega
  have hrank_real (x : X) :
      ((((univ.image (g x)).card - 1 : ℕ) : ℝ)) ≤
        (1 / 4 : ℝ) * ∑ e ∈ P, if e ∈ A x then 1 else 0 := by
    have hcast :
        (4 : ℝ) * ((((univ.image (g x)).card - 1 : ℕ) : ℝ)) ≤
          (((A x).filter fun e ↦ e ∈ P).card : ℝ) := by
      exact_mod_cast hrank x
    have hsum : (∑ e ∈ P, if e ∈ A x then (1 : ℝ) else 0) =
        (((A x).filter fun e ↦ e ∈ P).card : ℝ) := by
      have hfilter : P.filter (fun e ↦ e ∈ A x) =
          (A x).filter (fun e ↦ e ∈ P) := by
        ext e
        simp [and_comm]
      rw [← sum_filter, hfilter]
      simp
    rw [hsum]
    linarith
  calc
    (∑ x, w x * (((univ.image (g x)).card - 1 : ℕ)) ≤
        ∑ x, w x * ((1 / 4 : ℝ) * ∑ e ∈ P,
          if e ∈ A x then 1 else 0)) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrank_real x) (hw x)
    _ = (1 / 4 : ℝ) * ∑ e ∈ P,
        ∑ x, w x * (if e ∈ A x then 1 else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      ring
    _ ≤ (1 / 4 : ℝ) * ∑ _e ∈ P, (1 / 3 : ℝ) := by
      gcongr with e he
      exact hA e
    _ = ∑ _e ∈ P, (1 / 12 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul]
      ring

#print axioms eight_rank

end

end CutParityLaw.Triangles
