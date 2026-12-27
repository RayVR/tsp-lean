import TripleLines.Expanders

/-!
# Four gaps on each side of an odd block

A gap is a set of three edges. In each group the union of any two
gaps forms an even cut. An odd cut joins the two groups.
A proper coloring has four or more edges of one color on an even cut.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

private theorem even_column {w : Fin 4 → ℕ}
    (he : ∀ i j, i ≠ j → (w i + w j) % 2 = 0 ∧ w i + w j ≤ 2) :
    ∑ i, w i ≤ 2 + 2 * (w 0 % 2) := by
  have := he 0 1 (by decide)
  have := he 0 2 (by decide)
  have := he 0 3 (by decide)
  have := he 1 2 (by decide)
  have := he 1 3 (by decide)
  have := he 2 3 (by decide)
  simp [Fin.sum_univ_succ]
  omega

private theorem three_odd (m : Fin 4 → Fin 4 → ℕ)
    (he : ∀ i j, i ≠ j → ∀ d, Even (m i d + m j d) ∧ m i d + m j d ≤ 2)
    (ht : ∀ i, ∑ d, m i d = 3) :
    3 ≤ ∑ d, m 0 d % 2 := by
  have h : (12 : ℕ) ≤ 8 + 2 * ∑ d, m 0 d % 2 :=
    calc
      (12 : ℕ) = ∑ i, ∑ d, m i d := by simp [ht]
      _ = ∑ d, ∑ i, m i d := sum_comm
      _ ≤ ∑ d, (2 + 2 * (m 0 d % 2)) :=
        sum_le_sum fun d _ => even_column (w := fun i => m i d) fun i j h =>
          ⟨Nat.even_iff.mp (he i j h d).1, (he i j h d).2⟩
      _ = _ := by simp [sum_add_distrib,mul_sum]
  have hp := ht 0
  simp [Fin.sum_univ_succ] at hp h ⊢
  omega

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4}

/-- All intervals between two gaps in the same group have even order. -/
def Gaps (g : E → V × V) (T : Finset V) (P : Fin 4 → Finset E) :=
  (∀ i, (P i).card = 3) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j) ∧
    ∃ S ⊆ T, Even S.card ∧ border g S = P i ∪ P j

omit [Fintype V] in
private theorem count_union {P Q : Finset E} (hd : Disjoint P Q) (d : Fin 4) (k : E → Fin 4) :
    (edges k d ∩ (P ∪ Q)).card =
      (edges k d ∩ P).card + (edges k d ∩ Q).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right)]

/-- A color occurs four times or more on an even six-edge cut.
The parts can have arbitrary orders. No bipartition is necessary. -/
theorem four_on_six (hp : Proper g k) {T : Finset V} {P Q : Fin 4 → Finset E}
    (hP : Gaps g T P) (hQ : Gaps g T Q) (hd : Disjoint (P 0) (Q 0))
    {U : Finset V} (ho : Odd U.card) (hu : border g U = P 0 ∪ Q 0) :
    ∃ S ⊆ T, Even S.card ∧ (border g S).card = 6 ∧
      ∃ d, 4 ≤ (edges k d ∩ border g S).card := by
  by_contra! bad
  have h (A : Fin 4 → Finset E) (ha : Gaps g T A) :
      3 ≤ ∑ d, (edges k d ∩ A 0).card % 2 := by
    apply three_odd (fun i d => (edges k d ∩ A i).card) _ (fun i => (color_sum k _).trans (ha.1 i))
    intro i j h d
    obtain ⟨hd,S,ht,hs,he⟩ := ha.2 i j h
    have h6 : (border g S).card = 6 := by rw [he,card_union_of_disjoint hd,ha.1,ha.1]
    rw [← count_union hd,← he]
    have hx := hp.color_parity hs d
    have := Nat.even_iff.mp hx
    have := bad S ht hs h6 d
    exact ⟨hx,by omega⟩
  have hpq (d) : (edges k d ∩ P 0).card % 2 + (edges k d ∩ Q 0).card % 2 = 1 := by
    have hc : ¬ Even (edges k d ∩ border g U).card := by
      rw [even_iff_two_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,hp.color_mod_two,
        ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr ho
    rw [hu,count_union hd,Nat.even_iff] at hc
    omega
  have hl := Nat.add_le_add (h P hP) (h Q hQ)
  rw [← sum_add_distrib] at hl
  simp [hpq] at hl

#print axioms four_on_six

end
end RailBridge.OddRing
