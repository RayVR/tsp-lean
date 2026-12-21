import ThreeLinkRank
import RepairLaw

/-!
# Repair rank on a vertex subset

A partition bound on a vertex subset `W` gives a supermodular rank function
on edge subsets. The rank of each edge subset is not more than the sum of
its edge weights. A set `F` that obeys this rank bound connects `W`.
-/

namespace RailBridge

open Finset

private def shoreEnds {V E : Type} (g : E → V × V) (W : Finset V)
    (hd : ∀ e, (g e).1 ∈ W ∧ (g e).2 ∈ W) (e : E) : W × W :=
  (⟨(g e).1, (hd e).1⟩, ⟨(g e).2, (hd e).2⟩)

private def liftLabel {V : Type} [DecidableEq V] (W : Finset V)
    (h : W → W) (v : V) : V :=
  if hv : v ∈ W then (h ⟨v, hv⟩).1 else v

private theorem shore_part {V E : Type} [DecidableEq V] [Fintype E]
    (g : E → V × V) (W : Finset V)
    (hd : ∀ e, (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (x : E → ℝ)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0)
    (h : W → W) :
    ((univ.image h).card : ℝ) ≤ 1 +
      ∑ e, if h (shoreEnds g W hd e).1 ≠ h (shoreEnds g W hd e).2 then x e else 0 := by
  have himg : W.image (liftLabel W h) = (univ.image h).image Subtype.val := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨h ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, by simp [liftLabel, hw]⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w.1, w.2, by simp [liftLabel, w.2]⟩
  have hcard : (W.image (liftLabel W h)).card = (univ.image h).card := by
    rw [himg, card_image_of_injective _ Subtype.val_injective]
  have hsum :
      (∑ e, if liftLabel W h (g e).1 ≠ liftLabel W h (g e).2 then x e else 0) =
      ∑ e, if h (shoreEnds g W hd e).1 ≠ h (shoreEnds g W hd e).2 then x e else 0 := by
    refine sum_congr rfl fun e _ => ?_
    simp [liftLabel, shoreEnds, (hd e).1, (hd e).2, Subtype.ext_iff]
  simpa only [hcard, hsum] using hpart (liftLabel W h)

private theorem shore_connected {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (W : Finset V)
    (hd : ∀ e, (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (x : E → ℝ)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0) :
    Connected (shoreEnds g W hd) univ := by
  intro f hf i j
  by_contra hneq
  let h : W → W := fun w => if f w then i else j
  have hij : i ≠ j := fun heq => hneq (heq ▸ rfl)
  have hi : i ∈ univ.image h := by
    cases hfi : f i
    · have hfj : f j = true := by cases hfj : f j <;> simp_all
      exact mem_image.mpr ⟨j, mem_univ j, by simp [h, hfj]⟩
    · exact mem_image.mpr ⟨i, mem_univ i, by simp [h, hfi]⟩
  have hj : j ∈ univ.image h := by
    cases hfj : f j
    · exact mem_image.mpr ⟨j, mem_univ j, by simp [h, hfj]⟩
    · have hfi : f i = false := by cases hfi : f i <;> simp_all
      exact mem_image.mpr ⟨i, mem_univ i, by simp [h, hfi]⟩
  have hsub : ({i, j} : Finset W) ⊆ univ.image h :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have h2 : 2 ≤ (univ.image h).card := by
    calc
      2 = ({i, j} : Finset W).card := (card_pair hij).symm
      _ ≤ (univ.image h).card := card_le_card hsub
  have h0 :
      (∑ e, if h (shoreEnds g W hd e).1 ≠ h (shoreEnds g W hd e).2 then x e else 0) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    have heq : h (shoreEnds g W hd e).1 = h (shoreEnds g W hd e).2 := by
      simp [h, hf e (mem_univ e)]
    simp [heq]
  have hle := shore_part g W hd x hpart h
  rw [h0, add_zero] at hle
  have h2r : (2 : ℝ) ≤ ((univ.image h).card : ℝ) := by exact_mod_cast h2
  linarith

theorem shore_rank {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (W : Finset V) (hne : W.Nonempty)
    (hd : ∀ e, (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (x : E → ℝ) (hp : ∀ e, 0 ≤ x e)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0) :
    ∃ r : Finset E → ℕ, (∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q)) ∧
      (∀ P, (r P : ℝ) ≤ ∑ e ∈ P, x e) ∧
      ∀ F : Finset E, (∀ P, (r P : ℝ) ≤ ∑ e ∈ P, if e ∈ F then (1 : ℝ) else 0) →
        ∀ f : V → Bool, (∀ e ∈ F, f (g e).1 = f (g e).2) →
          ∀ i ∈ W, ∀ j ∈ W, f i = f j := by
  haveI : Nonempty W := hne.to_subtype
  let gW := shoreEnds g W hd
  have hall : Connected gW univ := shore_connected g W hd x hpart
  refine ⟨repairRank gW ∅, fun P Q => repairRank_supermodular hall ∅ P Q, ?_, ?_⟩
  · intro P
    obtain ⟨h, hh, hcard⟩ := repair_rank_labels hall ∅ P
    have hpos : 1 ≤ (univ.image h).card :=
      Finset.card_pos.mpr ((univ_nonempty (α := W)).image h)
    have hadd : (repairRank gW ∅ P : ℝ) + 1 = ((univ.image h).card : ℝ) := by
      have : repairRank gW ∅ P + 1 = (univ.image h).card := by omega
      exact_mod_cast this
    have hcut :
        (∑ e, if h (gW e).1 ≠ h (gW e).2 then x e else 0) ≤ ∑ e ∈ P, x e := by
      have hite : (∑ e : E, if e ∈ P then x e else 0) = ∑ e ∈ P, x e := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [← hite]
      refine sum_le_sum fun e _ => ?_
      by_cases he : e ∈ P
      · simp only [he, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact hp e
      · have heq : h (gW e).1 = h (gW e).2 := hh e (Or.inr he)
        simp [he, heq]
    have hle := shore_part g W hd x hpart h
    linarith
  · intro F hF f hf i hi j hj
    have hconn : Connected gW (∅ ∪ F) := connected_by_rank gW ∅ hall F hF
    exact hconn (fun w => f w.1)
      (fun e he => hf e (by simpa using he)) ⟨i, hi⟩ ⟨j, hj⟩

#print axioms shore_rank

end RailBridge
