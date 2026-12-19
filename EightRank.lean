import JointFee
import PartitionCharge
import PathSubtour

/-!
# General rank bounds from edge cuts

A cut bound of `2 * d` and an edge marginal bound of `d / 12` give the
partition bound of `1 / 12`.
-/

namespace CutParityLaw.Triangles

open Finset

noncomputable section

theorem repair_rank {X E V : Type} [Fintype X] [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] [Nonempty V]
    (d : ℕ) (hd : 0 < d)
    (ends : E → V × V) (S A : X → Finset E) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hA : ∀ e, ∑ x, w x * (if e ∈ A x then (1 : ℝ) else 0) ≤ (d : ℝ) / 12)
    (a : V → ℕ) (hbudget : ∑ i, a i ≤ 2 * d)
    (hcut : ∀ x (z : V → Bool), PathSubtour.Nonconstant z →
      (∀ e ∈ S x, z (ends e).1 = z (ends e).2) →
      2 * d ≤ ((A x).filter fun e ↦ z (ends e).1 ≠ z (ends e).2).card +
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
      d * ((univ.image (g x)).card - 1) ≤
        ((A x).filter fun e ↦ e ∈ P).card := by
    by_cases hcard : (univ.image (g x)).card ≤ 1
    · have hz : (univ.image (g x)).card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
      simp [hz]
    have hpart := RailBridge.partition_edges
      (fun e : ↥(A x) ↦ ends e) (g x) (2 * d) a (by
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
        have hh := hcut x z hn hs
        rw [subtype_filter_card x (fun e ↦ z (ends e).1 ≠ z (ends e).2)]
        simpa only [z, decide_eq_true_eq] using hh) (lt_of_not_ge hcard)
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
    have hdecomp : 2 * d * (univ.image (g x)).card =
        2 * (d * ((univ.image (g x)).card - 1)) + 2 * d := by
      have hm : 1 ≤ (univ.image (g x)).card := by omega
      calc
        2 * d * (univ.image (g x)).card
            = 2 * d * ((univ.image (g x)).card - 1 + 1) := by rw [Nat.sub_add_cancel hm]
        _ = 2 * (d * ((univ.image (g x)).card - 1)) + 2 * d := by ring
    omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrank_real (x : X) :
      ((((univ.image (g x)).card - 1 : ℕ) : ℝ)) ≤
        (1 / (d : ℝ)) * ∑ e ∈ P, if e ∈ A x then (1 : ℝ) else 0 := by
    have hcast :
        (d : ℝ) * ((((univ.image (g x)).card - 1 : ℕ) : ℝ)) ≤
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
    rw [hsum, one_div, inv_mul_eq_div, le_div_iff₀' hdR]
    exact hcast
  calc
    (∑ x, w x * (((univ.image (g x)).card - 1 : ℕ) : ℝ)) ≤
        ∑ x, w x * ((1 / (d : ℝ)) * ∑ e ∈ P,
          if e ∈ A x then (1 : ℝ) else 0) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrank_real x) (hw x)
    _ = (1 / (d : ℝ)) * ∑ e ∈ P,
        ∑ x, w x * (if e ∈ A x then (1 : ℝ) else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ sum_congr rfl fun x _ ↦ by ring
    _ ≤ (1 / (d : ℝ)) * ∑ _e ∈ P, ((d : ℝ) / 12) := by
      gcongr with e he
      exact hA e
    _ = ∑ _e ∈ P, (1 / 12 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul]
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
      calc
        1 / (d : ℝ) * ((P.card : ℝ) * ((d : ℝ) / 12))
            = (P.card : ℝ) * (((d : ℝ) * (1 / (d : ℝ))) * (1 / 12)) := by ring
        _ = (P.card : ℝ) * (1 / 12) := by rw [mul_one_div_cancel hdne, one_mul]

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
  refine repair_rank 4 (by decide) ends S A w hw ?_ a hbudget h8
  intro e
  have h := hA e
  norm_num at h ⊢
  exact h

theorem twelve_rank {X E V : Type} [Fintype X] [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] [Nonempty V]
    (ends : E → V × V) (S : X → Finset E) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hhalf : ∀ e, (∑ x, if e ∈ S x then w x else 0) = 1 / 2)
    (ht : ∑ x, w x = 1)
    (a : V → ℕ) (hbudget : ∑ i, a i ≤ 12)
    (hcut : ∀ x (z : V → Bool), PathSubtour.Nonconstant z →
      (∀ e ∈ S x, z (ends e).1 = z (ends e).2) →
      12 ≤ (univ.filter fun e ↦ z (ends e).1 ≠ z (ends e).2).card +
        ∑ i ∈ univ.filter (fun i => z i = true), a i) :
    RailBridge.PartitionBounds (fun _ : X ↦ ends) S w (fun _ ↦ 1 / 12) := by
  refine repair_rank 6 (by decide) ends S (fun x ↦ univ \ S x) w hw ?_ a hbudget ?_
  · intro e
    have hsplit : (∑ x, if e ∈ S x then w x else 0) +
        (∑ x, w x * (if e ∈ univ \ S x then (1 : ℝ) else 0)) = ∑ x, w x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases he : e ∈ S x
      · simp [he]
      · simp [he]
    have h1 := hhalf e
    have h6 : ((6 : ℕ) : ℝ) / 12 = 1 / 2 := by norm_num
    rw [h6]
    linarith
  · intro x z hz hs
    have hfilt : ((univ \ S x).filter fun e ↦ z (ends e).1 ≠ z (ends e).2) =
        (univ.filter fun e ↦ z (ends e).1 ≠ z (ends e).2) := by
      ext e
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, and_iff_right_iff_imp]
      intro hne heS
      exact hne (hs e heS)
    rw [hfilt]
    exact hcut x z hz hs

#print axioms repair_rank
#print axioms eight_rank
#print axioms twelve_rank

end

end CutParityLaw.Triangles
