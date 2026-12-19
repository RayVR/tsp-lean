import RationalSplitCover
import MatchedCutFour

/-!
# Three-edge cuts in cubic matching covers

An exact matching cover cannot contain all three edges of a three-edge cut
in one matching.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- If one matching contains a cut of three or more edges, then the cut has four or more edges. -/
theorem four_separated {R : Equiv.Perm (I × Bool)} {k : ℕ}
    {D : Fin (3 * k) → Finset I}
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (f : I × Bool → Bool)
    (hf : ∀ p, f (R p) = f p)
    (h3 : 3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (j : Fin (3 * k))
    (hs : ∀ i, f (i,false) ≠ f (i,true) → i ∈ D j) :
    4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card := by
  let S := univ.filter fun i => f (i,false) ≠ f (i,true)
  change 3 ≤ S.card at h3
  by_contra hn
  change ¬4 ≤ S.card at hn
  have hScard : S.card = 3 := by omega
  have hsub : S ⊆ D j := by
    intro i hi
    exact hs i (mem_filter.mp hi).2
  have hodd (l : Fin (3 * k)) : Odd ((S.filter fun i => i ∈ D l).card) := by
    have hp := matching_cut_parity (hd l) (fun p => (hf p).symm)
    change (S.card : ZMod 2) = ((S.filter fun i => i ∈ D l).card : ZMod 2) at hp
    apply ZMod.eq_one_iff_odd.mp
    rw [← hp, hScard]
    decide
  have hpos (l : Fin (3 * k)) : 1 ≤ (S.filter fun i => i ∈ D l).card :=
    (hodd l).pos
  have htotal : (∑ l, (S.filter fun i => i ∈ D l).card) = 3 * k := by
    calc
      _ = ∑ l, ∑ i ∈ S, if i ∈ D l then 1 else 0 := by
        apply sum_congr rfl
        intro l _
        symm
        simpa using Finset.sum_boole (α := ℕ) (fun i => i ∈ D l) S
      _ = ∑ i ∈ S, ∑ l, if i ∈ D l then 1 else 0 := by
        rw [sum_comm]
      _ = ∑ _i ∈ S, k := by
        apply sum_congr rfl
        intro i _
        simp [hfreq i]
      _ = 3 * k := by simp [hScard]
  have hjcard : (S.filter fun i => i ∈ D j).card = 3 := by
    rw [filter_eq_self.mpr hsub, hScard]
  have hstrict : 3 * k + 2 ≤ ∑ l, (S.filter fun i => i ∈ D l).card := by
    have himprove := sum_lt_sum (s := univ) (fun l _ => hpos l)
      ⟨j, mem_univ j, by rw [hjcard]; omega⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at himprove
    omega
  omega

#print axioms four_separated

end
end CutParityLaw.Triangles
