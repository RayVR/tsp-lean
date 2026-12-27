import FactorSwaps.SixAverage

/-!
# Levels through width ten

The cut size gives level min(s,m)+1 for a part of size s.
A largest part serves as the root and needs no charge.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

variable {R : Finset V}

omit [DecidableEq E] in
theorem shore_bound (hw : Ten.CutBound g) {s : ℕ} (hs : 1 ≤ s)
    (ha : s ≤ A.card) (hb : s ≤ (univ \ A).card) :
    2 * (min s 4 + 1) ≤ (border g A).card := by
  rw [card_border_boundary,Nat.mul_add,Nat.mul_one]
  refine hw _ _ (by omega) (min_le_right _ _) ?_
  rintro (_|_)
  · have ht : Ten.side (fun v => decide (v ∈ A)) false = univ \ A := by ext; simp [Ten.side]
    rw [ht]
    omega
  simpa [Ten.side,filter_mem_eq_inter] using (min_le_left s 4).trans ha

def levelFee (m : ℕ) (A : Finset V) : ℝ := 1 / 2 ^ (min A.card m + 1)

theorem level_price {m : ℕ} [Nonempty V] (hj : Joins g univ univ) (he : EvenState g univ)
    (hw : ∀ {A : Finset V} {s : ℕ}, 1 ≤ s → s ≤ A.card → s ≤ (univ \ A).card →
      2 * (min s m + 1) ≤ (border g A).card) (hr : R ∈ (clusters g D univ).parts)
    (hmax : ∀ B ∈ (clusters g D univ).parts, B.card ≤ R.card) :
    ∑ X, cycleWeight g X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, levelFee m B := by
  let C := (clusters g D univ).parts
  let π : V → ↥C := fun v => ⟨cell g D v,cell_mem g D v⟩
  let H : E → ↥C × ↥C := fun e => (π (g e).1,π (g e).2)
  let r : ↥C := ⟨R,hr⟩
  let level := fun B : ↥C => min B.val.card m + 1
  letI : Nonempty ↥C := ⟨r⟩
  have hf (B : ↥C) (v : V) (hv : v ∈ B.val) : π v = B :=
    Subtype.ext ((clusters g D univ).part_eq_of_mem B.property hv)
  have hc (B : ↥C) (S : Finset ↥C) (hB : B ∈ S) (hR : r ∉ S) :
      2 * level B ≤ (border H S).card := by
    let T := univ.filter fun v => π v ∈ S
    have hs : B.val ⊆ T := fun v hv => mem_filter.mpr ⟨mem_univ _,by rwa [hf B v hv]⟩
    have ht : R ⊆ univ \ T := fun v hv => by simp [T,hf r v hv,hR]
    have hEq : border H S = border g T := by ext; simp [H,T]
    rw [hEq]
    exact hw (card_pos.mpr ((clusters g D univ).nonempty_of_mem_parts B.property))
      (card_le_card hs) ((hmax B.val B.property).trans (card_le_card ht))
  have heH : EvenState H univ := fun f => he (f ∘ π)
  have hsup : supports H r level := by
    intro S
    refine ⟨?_,even_border heH S⟩
    suffices demand r level S ≤ (border H S).card / 2 by omega
    refine Finset.sup_le fun B _ => ?_
    split
    · exact Nat.zero_le _
    next hh =>
      by_cases hB : B ∈ S
      · have := hc B S hB (fun hR => hh (iff_of_true hB hR))
        omega
      have hR : r ∈ S := by_contra fun h => hh (iff_of_false hB h)
      have h := hc B (univ \ S) (by simp [hB]) (by simp [hR])
      rw [compl_border] at h
      omega
  obtain ⟨hs,hp,ht⟩ := free_fibres g D
  have hu := projected_excess hs (cycle_law hj) (fun v u h => (hp v u).mp h) ht
  rw [cycle_average] at hu
  refine (hu.trans (root_average hsup)).trans_eq ?_
  have eq : ∑ B : ↥C, levelFee m B.val = ∑ B ∈ C, levelFee m B := sum_attach C (levelFee m)
  rw [← add_sum_erase _ _ (mem_univ r),← add_sum_erase _ _ hr] at eq
  exact add_left_cancel eq

omit [Fintype V] [DecidableEq E] in
private theorem part_estimate (h4 : 4 ≤ A.card) (hb : 10 ≤ (border g A).card) :
    2 * (13/70) * levelFee 4 A + (1-13/70) * (factorCharge g A / (360:ℝ)) ≤
      37/448 * (border g A).card := by
  have h10 : (10:ℝ) ≤ (border g A).card := by exact_mod_cast hb
  rw [factorCharge,if_pos h4,levelFee,min_eq_right h4]
  push_cast
  linarith

omit [DecidableEq E] in
theorem part_price (hw : Ten.CutBound g) (ha : A.Nonempty) (hs : A.card ≤ (univ \ A).card) :
    2 * (13/70) * levelFee 4 A + (1-13/70) * (factorCharge g A / (360:ℝ)) ≤
      37/448 * (border g A).card := by
  have hn : 1 ≤ A.card := card_pos.mpr ha
  have hc := shore_bound hw hn le_rfl hs
  by_cases h4 : 4 ≤ A.card
  · exact part_estimate h4 (by omega)
  have h : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    rw [min_eq_left (by omega)] at hc
    exact_mod_cast hc
  rw [factorCharge,if_neg h4]
  unfold levelFee allowance
  interval_cases hA : A.card <;> norm_num [hA] <;> push_cast at h <;> linarith only [h]

omit [Fintype V] in
theorem root_price (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6)
    (ha : A.Nonempty) : factorCharge g A / (360:ℝ) ≤ (border g A).card / (10:ℝ) := by
  by_cases h4 : 4 ≤ A.card
  · rw [factorCharge,if_pos h4]
    push_cast
    exact le_of_eq (by ring)
  have hn : 1 ≤ A.card := card_pos.mpr ha
  have h : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    have := paid_counts hg hl A
    have := hG A ha (by omega)
    exact_mod_cast (show 2 * (A.card + 1) ≤ (border g A).card by omega)
  rw [factorCharge,if_neg h4]
  unfold allowance
  interval_cases hA : A.card <;> norm_num [hA] <;> push_cast at h <;> linarith only [h]

#print axioms level_price
#print axioms part_price
#print axioms root_price

end
end RailBridge.FactorSwap
