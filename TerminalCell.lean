import MedianErrors

/-!
# Remainders at a terminal node
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {B W Z : Finset V} {f : V → V → V → ℝ}

omit [Fintype V] in
private theorem single_hits (hz : Z.card ≤ 1) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : hits Z a b c ≤ 1 := by
  have h := card_le_one.mp hz
  unfold hits
  split_ifs <;> first | decide | exact (hab (h _ (by assumption) _ (by assumption))).elim |
    exact (hac (h _ (by assumption) _ (by assumption))).elim |
    exact (hbc (h _ (by assumption) _ (by assumption))).elim

private theorem two_hits (B : Finset V) (a b c : V) :
    (contained B + sends Bᶜ) a b c = if 2 ≤ hits B a b c then 1 else 0 := by
  simp only [Pi.add_apply,contained,sends]
  have h := hits_compl B a b c
  split_ifs <;> first | omega | norm_num

/-- At a terminal, the complementary shore pays for the nonzero remainders.
The proof uses the neutral subset with each sign. -/
theorem terminal_cell (hu : TripleWeights U) (hB : large B)
    (hd : Disjoint W Z) (h : W ∪ Z = B)
    (hn : ∀ a b c, 0 ≤ f a b c)
    (he : ∀ a b c, 2 ≤ hits B a b c → 0 < hits W a b c → 1 ≤ f a b c) :
    (W.card : ℝ) ≤ weigh U f + shoreSlack U Bᶜ := by
  have hcard : (W.card : ℝ) + Z.card = B.card := by
    exact_mod_cast (card_union_of_disjoint hd).symm.trans (congrArg card h)
  have hh (a b c : V) : hits B a b c = hits W a b c + hits Z a b c := by
    rw [← h,hits_union_add hd]
  have hBc := shoreSlack_nonneg hu (A := Bᶜ) ⟨hB.2,by simpa using hB.1⟩
  by_cases hz : Z.card ≤ 1
  · have hle : weigh U (contained B + sends Bᶜ) ≤ weigh U f := by
      apply weigh_le_distinct hu
      intro a b c hab hac hbc
      rw [two_hits]
      split
      · rename_i ht
        exact he a b c ht (by have := single_hits hz hab hac hbc; have := hh a b c; omega)
      exact hn a b c
    rw [weigh_majority hu] at hle
    linarith [shoreSlack_nonneg hu hB,Nat.cast_nonneg (α := ℝ) Z.card]
  have hsub : Z ⊆ B := by rw [← h]; exact subset_union_right
  have hz' : large Z := ⟨by omega,hB.2.trans (card_le_card (fun i hi => mem_compl.mpr (fun h => mem_compl.mp hi (hsub h))))⟩
  have h₁ : weigh U (contained B + sends Bᶜ) ≤ weigh U (f + (contained Z + sends Zᶜ)) := by
    apply weigh_le hu
    intro a b c
    change _ ≤ f a b c + (contained Z + sends Zᶜ) a b c
    rw [two_hits,two_hits]
    have hh' := hh a b c
    have hp := hn a b c
    split_ifs with h1 h2
    · linarith
    · linarith [he a b c h1 (by omega)]
    · linarith
    · linarith
  rw [weigh_majority hu B,map_add,weigh_majority hu] at h₁
  have h₂ : weigh U (contained B) ≤ weigh U (f + contained Z) := by
    apply weigh_le hu
    intro a b c
    simp only [Pi.add_apply,contained]
    have hh' := hh a b c
    have hp := hn a b c
    split_ifs with h1 h2
    · linarith
    · linarith [he a b c (by omega) (by omega)]
    · linarith
    · linarith
  rw [map_add] at h₂
  have hZc := shoreSlack_nonneg hu (A := Zᶜ) ⟨hz'.2,by simpa using hz'.1⟩
  unfold shoreSlack at *
  linarith


#print axioms terminal_cell
end
end HalfCuts
