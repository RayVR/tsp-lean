import BandBits

/-!
# State counts for the six labels

At a nonroot vertex each split occurs two times.
At the root each permitted state occurs two times.
-/

namespace RailBridge.Paired.CycleBand
open Finset
noncomputable section

private def row (a b c : Fin 6 → Bool) (h : Fin 6) :=
  cutState (bits (a h) (b h) (c h))

private abbrev Counts (r : Fin 6 → Fin 4) (k : Fin 4) : Prop :=
  ∀ s : Fin 4, (univ.filter fun h => r h = s).card = if s = k then 0 else 2

private def leftPair (k : Fin 4) := atPair (first k 0) (first k 1)
private def rightPair (k : Fin 4) := atPair (last k 1) (last k 2)

private theorem center_counts :
    ∀ k, Counts (row (rightPair k) (atRoot k) (leftPair k)) k := by decide

private theorem left_counts :
    ∀ k, Counts (row (atRoot k) (leftPair k) (atPair (first k 1) (first k 2))) 0 := by
  decide

private theorem right_counts :
    ∀ k, Counts (row (atPair (last k 0) (last k 1)) (rightPair k) (atRoot k)) 0 := by
  decide

private theorem price {r : Fin 6 → Fin 4} {k : Fin 4} (h : Counts r k) (z : Fin 4 → ℝ) :
    ∑ i, z (r i) = ∑ s, if s = k then 0 else 2 * z s := by
  calc
    _ = ∑ i, ∑ s : Fin 4, if r i = s then z s else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul,h]
      split <;> norm_num

private theorem middle {a b c d : Fin 6} (hd : Distinct a b c d) (z : Fin 4 → ℝ) :
    ∑ h, z (row (atPair a b) (atPair b c) (atPair c d) h) =
      ∑ s, if s = 0 then 0 else 2 * z s := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have expr (h : Fin 6) : z (row (atPair a b) (atPair b c) (atPair c d) h) =
      z 2 + (if h = a then z 3 - z 2 else 0) + (if h = d then z 3 - z 2 else 0)
        + (if h = b then z 1 - z 2 else 0) + (if h = c then z 1 - z 2 else 0) := by
    by_cases ha : h = a
    · subst h
      simp [row, atPair, bits, cutState, hab,hac,had]
    by_cases hb : h = b
    · subst h
      simp [row, atPair, bits, cutState, ha,hbc,hbd]
    by_cases hc : h = c
    · subst h
      simp [row, atPair, bits, cutState, ha,hb,hcd]
    by_cases he : h = d
    · subst h
      simp [row, atPair, bits, cutState, ha,hb,hc]
    simp [row, atPair, bits, cutState, ha,hb,hc,he]
  simp_rw [expr]
  rw [Fin.sum_univ_four]
  simp [sum_add_distrib]
  ring

variable {m : ℕ} {k : Fin 4} {l : ℕ → Fin 6}

theorem local_sum (hm : 7 ≤ m) (hl : Labels m k l) (i : City m) (z : Fin 4 → ℝ) :
    ∑ h, z (cutState (paint (bit k l h) ∘ ports i)) =
      ∑ s, if s = (if i = 0 then k else 0) then 0 else 2 * z s := by
  simp_rw [read_bits]
  by_cases hi : i = 0
  · subst i
    have h₁ : (back (0 : City m)).val = m := by simp [back]
    have h₂ : (front (0 : City m)).val = 1 := by simp [front,Ne.symm (show m ≠ 0 by omega)]
    simp only [if_true,h₁,h₂,Fin.val_zero, (bits_right hm hl _).2,(bits_left hl _).1]
    exact price (center_counts k) z
  rw [if_neg hi]
  have hv : i.val ≠ 0 := Fin.val_ne_of_ne hi
  by_cases he : i.val = m
  · have h₁ : (back i).val = m-1 := by simp [back,hv,he,show m ≠ 0 by omega]
    have h₂ : (front i).val = 0 := by simp [front,he]
    simp only [h₁,h₂,he,(bits_right hm hl _).1,(bits_right hm hl _).2]
    exact price (right_counts k) z
  have hb : (back i).val = i.val-1 := by simp [back,hv]
  have hf : (front i).val = i.val+1 := by simp [front,he]
  rw [hb,hf]
  by_cases h1 : i.val = 1
  · rw [h1]
    simp only [Nat.reduceSub,Nat.reduceAdd,(bits_left hl _).1,(bits_left hl _).2]
    exact price (left_counts k) z
  have hd := window hl (i.val-2) (by omega)
  rw [show i.val-2+1 = i.val-1 by omega,show i.val-2+2 = i.val by omega,
    show i.val-2+3 = i.val+1 by omega] at hd
  simp only [bit,if_neg hv,if_neg (by omega : i.val-1 ≠ 0),Nat.succ_ne_zero,
    if_false,Nat.add_sub_cancel,show i.val-1-1 = i.val-2 by omega]
  exact middle hd z

#print axioms local_sum
end
end RailBridge.Paired.CycleBand
