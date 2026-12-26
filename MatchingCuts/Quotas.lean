import MatchingCuts.Halves

/-!
# Four slot restrictions for two partitions of ten ports

A set of unavailable ports can block only the slots that require
an edge of that set. Two similar partitions admit a common set
of four ports. Require between one and three heads there.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

variable {U D Z R P Q : Finset E}

/-- The first four slots have prescribed lists. -/
def blocked (q : ℕ → Finset E) (Z : Finset E) :=
  ((range 4).filter fun j => q j ⊆ Z).card

def Fits (U T : Finset E) (q : ℕ → Finset E) :=
  ∀ Z ⊆ U, blocked q Z ≤ (T ∩ Z).card

/-- Equality with two units to spare has only two nontrivial forms.
In each, a particular four-set differs from the direct ports. -/
def Room (U D : Finset E) (q : ℕ → Finset E) :=
  (∀ j, q j ⊆ U) ∧ ∀ Z ⊆ U, 0 < blocked q Z →
    2 * blocked q Z + 2 ≤ Z.card ∧
    (2 * blocked q Z + 2 = Z.card →
      Z.card = 10 ∨ (Z.card = 4 ∧ Z ≠ D) ∨ (Z.card = 6 ∧ U \ Z ≠ D))

def separates (U P T : Finset E) := T ≠ P ∧ T ≠ U \ P

omit [Fintype E] in
theorem blocked_count (q : ℕ → Finset E) (Z : Finset E) :
    blocked q Z = (if q 0 ⊆ Z then 1 else 0) + (if q 1 ⊆ Z then 1 else 0) +
      (if q 2 ⊆ Z then 1 else 0) + (if q 3 ⊆ Z then 1 else 0) := by
  rw [blocked,card_filter]
  simp only [sum_range_succ,sum_range_zero,zero_add]

omit [Fintype E] in
theorem relative_twice (h : P ⊆ U) : U \ (U \ P) = P := by
  ext e
  simp only [mem_sdiff]
  have : e ∈ P → e ∈ U := fun h' => h h'
  tauto

omit [Fintype E] in
private theorem quota_separates (hpos : 1 ≤ (T ∩ R).card)
    (hneg : 2 ≤ (T ∩ (U \ R)).card) (hc : T.card = 5) (hr : R.card = 4)
    (h : R ⊆ P ∨ R ⊆ U \ P) : separates U P T := by
  have ha : ¬ R ⊆ T := by
    intro ht
    have hd : Disjoint R (T ∩ (U \ R)) :=
      disjoint_left.mpr (fun _ he he' => (mem_sdiff.mp (mem_inter.mp he').2).2 he)
    have hn := card_le_card (union_subset ht (show T ∩ (U \ R) ⊆ T from inter_subset_left))
    rw [card_union_of_disjoint hd] at hn
    omega
  obtain ⟨e,he⟩ := card_pos.mp hpos
  obtain ⟨he,h'⟩ := mem_inter.mp he
  rcases h with h|h
  · exact ⟨fun ht => ha (ht.symm ▸ h),fun ht => (mem_sdiff.mp
      (show e ∈ U \ P from ht ▸ he)).2 (h h')⟩
  exact ⟨fun ht => (mem_sdiff.mp (h h')).2 (ht ▸ he),fun ht => ha (ht.symm ▸ h)⟩

omit [Fintype E] in
theorem four_quota (hc : U.card = 10) (hs : R ⊆ U) (hr : R.card = 4) (hd : R ≠ D) :
    ∃ q, Room U D q ∧ ∀ T : Finset E, T.card = 5 → Fits U T q →
      ∀ P, R ⊆ P ∨ R ⊆ U \ P → separates U P T := by
  let q (j : ℕ) := if j = 0 then R else if j < 3 then U \ R else U
  have hk (Z : Finset E) : blocked q Z =
      (if R ⊆ Z then 1 else 0) + (if U \ R ⊆ Z then 1 else 0) +
      (if U \ R ⊆ Z then 1 else 0) + (if U ⊆ Z then 1 else 0) := by
    rw [blocked_count]
    rfl
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro j
    unfold q
    split
    · exact hs
    split
    · exact sdiff_subset
    exact Subset.rfl
  · intro Z hz h
    rw [hk] at h ⊢
    have hh : (U \ R).card = 6 := by rw [card_sdiff hs,hc,hr]
    by_cases he : U ⊆ Z
    · rw [if_pos he,if_pos (hs.trans he),if_pos (sdiff_subset.trans he)] at *
      have : Z.card = 10 := (congrArg Finset.card (Subset.antisymm hz he)).trans hc
      exact ⟨by omega,fun _ => .inl this⟩
    rw [if_neg he] at h ⊢
    by_cases ha : R ⊆ Z
    · have hb : ¬ U \ R ⊆ Z := by
        intro hb
        apply he
        intro e hv
        by_cases ht : e ∈ R
        · exact ha ht
        exact hb (mem_sdiff.mpr ⟨hv,ht⟩)
      rw [if_pos ha,if_neg hb] at h ⊢
      have := card_le_card ha
      refine ⟨by omega,fun h' => .inr (.inl ⟨by omega,?_⟩)⟩
      exact fun hD => hd ((eq_of_subset_of_card_le ha (by omega)).trans hD)
    rw [if_neg ha] at h ⊢
    by_cases hb : U \ R ⊆ Z
    · rw [if_pos hb] at h ⊢
      have := card_le_card hb
      refine ⟨by omega,fun h' => .inr (.inr ⟨by omega,?_⟩)⟩
      rw [← eq_of_subset_of_card_le hb (by omega),relative_twice hs]
      exact hd
    rw [if_neg hb] at h
    omega
  intro T ht hf P hp
  have h₁ := hf R hs
  have h₂ := hf (U \ R) sdiff_subset
  rw [hk,if_pos (Subset.rfl : R ⊆ R)] at h₁
  rw [hk,if_pos (Subset.rfl : U \ R ⊆ U \ R)] at h₂
  exact quota_separates (by omega) (by omega) ht hr hp

#print axioms four_quota

end
end RailBridge.Paired.Ten
