import RepairTriangle
import LevelTrade

/-!
# Color changes in the same direction

Start with an arbitrary reference coloring. For each direction of
transfer, test only sets that can move together. A smallest violation
must have a strict interaction across each partition of the set.
Changes in opposite directions can only decrease the upper bound.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E W I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : E → W × W} {p : I → ℝ} {x : I → E → Bool}

/- A bound on each part implies the bound on their union unless
the value on the union increases strictly across the partition. -/
omit [Fintype E] in
private theorem cover_sum (F : Finset E → ℝ) (v : E → ℝ) (S : Finset E)
    (h : ∀ U ⊆ S, U.Nonempty →
      (∀ R ⊂ U, R.Nonempty → F R + F (U \ R) < F U + F ∅) →
      F U + ∑ e ∈ U, v e ≤ F ∅) :
    F S + ∑ e ∈ S, v e ≤ F ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    by_contra! hbad
    have hp : ¬ ∀ R ⊂ S, R.Nonempty → F R + F (S \ R) < F S + F ∅ :=
      fun hr => not_le.mpr hbad (h S Subset.rfl hn hr)
    push_neg at hp
    obtain ⟨R,hr,hne,hge⟩ := hp
    have ha := ih R hr (fun U hu => h U (hu.trans hr.1))
    have hb := ih _ (sdiff_ssubset hr.1 hne)
      (fun U hu => h U (hu.trans sdiff_subset))
    linarith only [ha,hb,hge,hbad,sum_sdiff hr.1 (f := v)]

private theorem transfer_row (hall : Connected G univ) (P : Finset E)
    (t y : E → Bool) (v : E → ℝ) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let L := ∑ b, k (color t b)
    let F (b : Bool) (S : Finset E) := k (color t b \ S) + k (color t (!b) ∪ S)
    (∀ b S, S ⊆ P ∩ color t b → S.Nonempty → S ⊆ color y (!b) →
      (∀ R ⊂ S, R.Nonempty → F b R + F b (S \ R) < F b S + L) →
      F b S + ∑ e ∈ S, v e ≤ L) →
    (∑ b, k (color y b)) + (∑ e ∈ P, v e * diff (t e) (y e)) ≤ L := by
  intro k L F h
  let Z (b : Bool) := P ∩ color t b ∩ color y (!b)
  have h₀ (b) : F b ∅ = L := by
    cases b <;> simp [F,L,Fintype.sum_bool,add_comm]
  have h₁ (b) : F b (Z b) + ∑ e ∈ Z b, v e ≤ L := by
    rw [← h₀ b]
    apply cover_sum
    rw [h₀]
    exact fun S hs hn => h b S (hs.trans inter_subset_left) hn (hs.trans inter_subset_right)
  have hd (b : Bool) : k (color t b) + k (color y b) ≤
      k (color t b \ Z b) + k (color t b ∪ Z (!b)) := by
    unfold k
    simp only [repairRank_eq_fee hall]
    have hI : (color t b ∪ Pᶜ) ∩ (color y b ∪ Pᶜ) = (color t b \ Z b) ∪ Pᶜ := by
      ext e
      by_cases h : e ∈ P <;> cases b <;> cases ht : t e <;> cases hy : y e <;>
        simp [color,Z,h,ht,hy]
    have hU : (color t b ∪ Pᶜ) ∪ (color y b ∪ Pᶜ) = (color t b ∪ Z (!b)) ∪ Pᶜ := by
      ext e
      by_cases h : e ∈ P <;> cases b <;> cases ht : t e <;> cases hy : y e <;>
        simp [color,Z,h,ht,hy]
    rw [← hI,← hU]
    exact cross_fee hall _ _
  have heq : (∑ e ∈ P, v e * diff (t e) (y e)) =
      (∑ e ∈ Z true, v e) + ∑ e ∈ Z false, v e := by
    have he (b : Bool) : Z b = P.filter fun e => t e = b ∧ y e = !b := by
      ext e
      simp [Z,color,and_assoc]
    rw [he,he,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases ht : t e <;> cases hy : y e <;> norm_num [diff]
  have ht := h₁ true
  have hf := h₁ false
  simp only [F,L,Fintype.sum_bool,Bool.not_true,Bool.not_false] at ht hf
  have hdt := hd true
  have hdf := hd false
  simp only [Bool.not_true,Bool.not_false] at hdt hdf
  rw [heq]
  simp only [L,Fintype.sum_bool]
  linarith only [ht,hf,hdt,hdf]

/-- Use a credit for each edge that changes from a reference coloring.
Only one direction at a time needs a test. The reference coloring need
not have even degrees. The credits can have either sign. -/
theorem transfer_cover (hall : Connected G univ) (P : Finset E)
    (hp : p ∈ stdSimplex ℝ I) (x : I → E → Bool) (t : E → Bool) (v : E → ℝ) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let L := ∑ b, k (color t b)
    let F (b : Bool) (S : Finset E) := k (color t b \ S) + k (color t (!b) ∪ S)
    (∀ b S, S ⊆ P ∩ color t b → S.Nonempty → (∃ i, 0 < p i ∧ S ⊆ color (x i) (!b)) →
      (∀ R ⊂ S, R.Nonempty → F b R + F b (S \ R) < F b S + L) →
      F b S + ∑ e ∈ S, v e ≤ L) →
    (∑ i, p i * ∑ b, k (color (x i) b)) +
      (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) ≤ L := by
  intro k L F h
  have hv : (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) =
      ∑ i, p i * ∑ e ∈ P, v e * diff (t e) (x i e) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => mul_left_comm _ _ _
  rw [hv,← sum_add_distrib]
  simp only [← mul_add]
  refine (sum_le_sum (s := univ) (g := fun i => p i * L) fun i _ => ?_).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])
  rcases (hp.1 i).eq_or_lt with he|hi
  · simp [← he]
  exact mul_le_mul_of_nonneg_left
    (transfer_row hall P t (x i) v fun b S hs hn hS => h b S hs hn ⟨i,hi,hS⟩) hi.le

#print axioms transfer_cover
end
end RailBridge.Paired
