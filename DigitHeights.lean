import DigitSteps
import LabelDistances

/-!
# Transport on the cyclic projection

There is no cap or additive error in this test. For prescribed labels,
a bound on all translated height differences is equivalent to a
permutation that advances one label on every arc.
-/

namespace RailBridge.Digits
open Finset
noncomputable section

open RailBridge.Layers

variable {L D s : ℕ} {W : Type} [Fintype W]
    {u : W → ZMod ((2*L+1)^D)} {h : W → ZMod s} {B : ℝ}

/-- Use all integer functions with slope at most one on the fixed shifts. -/
def ShiftBound (L D : ℕ) (u : W → ZMod ((2*L+1)^D)) (h : W → ZMod s) (B : ℝ) : Prop :=
  ∀ F : ZMod s → ZMod ((2*L+1)^D) → ℤ,
    (∀ k x, ∀ z ∈ shifts L D, F k x ≤ F k (x+z) + 1) →
    (↑(∑ i, (F (h i) (u i) - F (h i + 1) (u i))) : ℝ) ≤ B

/-- A permutation that advances one label controls all the prices at once. -/
theorem ShiftBound.of_perm (σ : Equiv.Perm W) (ha : ∀ i, h (σ i) = h i + 1)
    (hc : ∑ i, (distance L D (u i) (u (σ i)) : ℝ) ≤ B) : ShiftBound L D u h B := by
  intro F hf
  have h₁ : (∑ i, (F (h i) (u i) - F (h i + 1) (u i))) ≤
      ∑ i, (distance L D (u i) (u (σ i)) : ℤ) := by
    rw [sum_sub_distrib,← Equiv.sum_comp σ (fun i => F (h i) (u i)),← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [ha i,distance_symm L D (u i)]
    have := shift_lipschitz _ (hf (h i + 1)) (u (σ i)) (u i)
    omega
  exact le_trans (by exact_mod_cast h₁) hc

private theorem profile [Fintype (ZMod ((2*L+1)^D))] (x y : ZMod ((2*L+1)^D)) :
    boxDist (distance L D) x y = distance L D x y := by
  apply le_antisymm
  · refine Finset.sup_le fun z _ => ?_
    have h₁ := distance_triangle L D x y z
    have h₂ := distance_triangle L D y x z
    rw [distance_symm L D y x] at h₂
    unfold Nat.dist
    omega
  simpa only [distance_self,Nat.dist_zero_right] using box_coord (distance L D) x y y

/-- Use the distance coordinates on the group for the dual heights.
A cap above the budget excludes all exceptional arcs. -/
theorem ShiftBound.perm [Nonempty W] [DecidableEq W] (hb : ShiftBound L D u h B) :
    ∃ σ : Equiv.Perm W, (∀ i, h (σ i) = h i + 1) ∧
      ∑ i, (distance L D (u i) (u (σ i)) : ℝ) ≤ B := by
  haveI : NeZero ((2*L+1)^D) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨R,hR⟩ := exists_nat_gt B
  let v (i) := distance L D (u i)
  obtain ⟨F,σ,hF,he⟩ := optimal_heights v h R
  have hu (k : ZMod s) (x : ZMod ((2*L+1)^D)) (z) (hz : z ∈ shifts L D) :
      F k (distance L D x) ≤ F k (distance L D (x+z)) + 1 := by
    have ht := unit_lipschitz _ (hF.unit k) (distance L D x) (distance L D (x+z))
    have hs : boxDist id (distance L D x) (distance L D (x+z)) ≤ 1 :=
      (profile x (x+z)).trans_le (step_le _ hz)
    omega
  have hc : (heightDrop v h F : ℝ) ≤ B := hb (fun k x => F k (distance L D x)) hu
  rw [he,Int.cast_sum] at hc
  let f (i) := stepPrice (boxDist v) R h i (σ i)
  have hsum : ∑ i, (f i : ℝ) ≤ B := by simpa only [Int.cast_natCast] using hc
  have hgood (i) : h (σ i) = h i + 1 ∧ distance L D (u i) (u (σ i)) = f i := by
    have hle : (f i : ℝ) ≤ B := (single_le_sum (f := fun j => (f j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i)).trans hsum
    have hlt : f i < R := by exact_mod_cast hle.trans_lt hR
    have hp : boxDist v i (σ i) = distance L D (u i) (u (σ i)) := profile _ _
    unfold f stepPrice at hlt ⊢
    split at hlt
    next he =>
      have hd := (min_lt_iff.mp hlt).resolve_right (lt_irrefl _)
      exact ⟨he,by rw [if_pos he,min_eq_left hd.le,hp]⟩
    exact (lt_irrefl _ hlt).elim
  refine ⟨σ,fun i => (hgood i).1,?_⟩
  simpa only [fun i => (hgood i).2] using hsum

/-- The equality of the class sizes follows from the test itself. -/
theorem ShiftBound.balanced [Nonempty W] [DecidableEq W] [NeZero s]
    (hb : ShiftBound L D u h B) (k : ZMod s) :
    s * (univ.filter fun i => h i = k).card = Fintype.card W := by
  obtain ⟨σ,ha,_⟩ := hb.perm
  let C (t : ZMod s) := univ.filter fun i => h i = t
  have he (t : ZMod s) : (C t).card = (C (t+1)).card := by
    have ht : (C t).image σ = C (t+1) := by
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      simp [C,σ.injective.eq_iff,ha]
    exact (card_image_of_injective _ σ.injective).symm.trans (congrArg card ht)
  have hn (n : ℕ) : (C n).card = (C 0).card := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← he,ih]
  have hc (t : ZMod s) : (C t).card = (C 0).card := by
    simpa only [ZMod.natCast_zmod_val] using hn t.val
  have hv : (univ : Finset W).card = ∑ t : ZMod s, (C t).card :=
    card_eq_sum_card_fiberwise (f := h) fun _ _ => mem_univ _
  simp_rw [hc] at hv
  rw [card_univ,sum_const,card_univ,ZMod.card,smul_eq_mul] at hv
  change s * (C k).card = _
  rw [hc,hv]

#print axioms ShiftBound.balanced
#print axioms ShiftBound.of_perm
#print axioms ShiftBound.perm

end
end RailBridge.Digits
