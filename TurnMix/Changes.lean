import TurnMix.Rotation

/-!
# A common list of changes on one Euler circuit

Each set of changes depends only on the parities in a row.
The cost bound holds for all nonnegative prices and all column choices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {z : I → Bool}
open scoped Classical

theorem changes_with_load [Nonempty I] (hR : ∀ p, p.1 ≠ (R p).1)
    {m : ℕ} {f : Fin (3*m) → I × Bool → ℕ} {B : I × Bool → ℕ}
    (hf : SplitRows R 2 f) (ht : ∀ i, portTotal R f i = 2*m)
    (hb : ∀ e, (∑ j, f j e) ≤ B e) (hr : Single R) :
    ∃ D : Fin (3*m) → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 2*m) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ ∑ p, B p * w p := by
  let D := fun j => univ.filter fun i => portBit R (f j) (i,false) = 1
  refine ⟨D,fun i => ?_,fun U hU w hp => ?_⟩
  · have he (j i) : portBit R (f j) (i,false) = if i ∈ D j then 1 else 0 := by
      simp only [D,mem_filter,mem_univ,true_and,portBit]
      split <;> omega
    have h := ht i
    simp only [portTotal,he,← card_filter] at h
    omega
  calc
    _ ≤ ∑ j, ∑ p, (f j p : ℝ) * w p := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨S,b,hS,hs⟩ := switch_lower hR hr hU w hp (f j) (hf.1 j) (hf.2.2.1 j)
      have he : D j = S := by
        ext i
        simp [D,hS]
      rw [he]
      apply le_trans _ hs
      rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) b with rfl|rfl
      · exact min_le_left _ _
      exact min_le_right _ _
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb p) (hp p)

theorem changes_of_rows [Nonempty I] (hR : ∀ p, p.1 ≠ (R p).1)
    {m : ℕ} {f : Fin (3*(800*m)) → I × Bool → ℕ}
    (hf : SplitRows R 2 f) (ht : ∀ i, portTotal R f i = 2*(800*m))
    (hb : ∀ e, (∑ j, f j e) ≤ 1598*m) (hr : Single R) :
    ∃ D : Fin (3*(800*m)) → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 1600*m) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 1598*m * ∑ p, w p := by
  obtain ⟨D,he,h⟩ := changes_with_load hR hf ht (B := fun _ => 1598*m) hb hr
  refine ⟨D,fun i => by rw [he]; omega,fun U hU w hp => ?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum] using h U hU w hp

/-- One list suffices for all prices. The coefficient on each edge
is 1598 instead of the limit of 1600 per unit of the multiplier. -/
theorem common_changes (hn : 4 ≤ Fintype.card I) (hz : ∀ p, z p.1 ≠ z (R p).1)
    (hw : Ten.CutBound (edge R)) (hr : Single R) :
    let m := (allCycles (edge R)).card * Fintype.card (Coloring (edge R))
    0 < m ∧ ∃ D : Fin (3*(800*m)) → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 1600*m) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 1598*m * ∑ p, w p := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hR : ∀ p, p.1 ≠ (R p).1 := fun p h => hz p (congrArg z h)
  obtain ⟨hm,f,hf,ht,hb⟩ := exact_rotation hn hz hw
  exact ⟨hm,changes_of_rows hR hf ht hb hr⟩

#print axioms common_changes

end
end RailBridge.FactorSwap
