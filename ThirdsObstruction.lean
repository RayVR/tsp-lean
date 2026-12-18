import ReducedObstruction

/-!
# Small rounding gaps and the denominators three and four
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A gap of two suffices for all denominators. A gap of three suffices for even denominators. -/
theorem small_gap_round (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) (he : ∀ i j, Even (lengthSum M i j))
    (hg : k * (M.card ⌈/⌉ k) - M.card ≤ 2 ∨
      Even k ∧ k * (M.card ⌈/⌉ k) - M.card ≤ 3) :
    ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) (used U) := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨K,hc,hmK,hl,heK,hp⟩ := tree_uncross hu.feasible hk r M hm he
  rw [← hc] at hg ⊢
  refine le_trans ?_ hp
  let L := K.filter large
  let q := fun a => K.count (leaf r a)
  have hcount : K.card = L.card + ∑ v, q v := leaf_count hn r K hmK
  have hsub : L ≤ K := Multiset.filter_le _ _
  have hmL (S : Finset V) (hS : S ∈ L) : large S ∧ r ∉ S :=
    ⟨(Multiset.mem_filter.mp hS).2,(hmK S (Multiset.mem_of_le hsub hS)).2⟩
  have hlL (A : Finset V) (ha : A ∈ L) (B : Finset V) (hb : B ∈ L) :=
    hl A (Multiset.mem_of_le hsub ha) B (Multiset.mem_of_le hsub hb)
  have hlen (a b : V) (hab : a ≠ b) : lengthSum K a b = lengthSum L a b + q a + q b :=
    leaf_lengths hn r K hmK a b hab
  have heL (a b : V) : Even (lengthSum L a b + q a + q b) := by
    by_cases hab : a = b
    · subst b
      simp [lengthSum,across]
    rw [← hlen a b hab]
    exact heK a b
  rw [hcount] at hg ⊢
  rw [tree_arms hu.feasible K k q (lengthSum L) hlen]
  by_contra! hf
  rcases hg with hg|⟨hke,hg⟩
  · exact Nat.not_le_of_lt (violation_gap hu hk r L q hmL hlL heL hf).1 hg
  exact Nat.not_le_of_lt (even_violation_gap hu hn hk hke r L q hmL hlL heL hf) hg

/-- Each symmetric triple projection satisfies all cuts with denominator three. -/
theorem thirds (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 3 (used U) := by
  by_contra hf
  obtain ⟨_,_,_,_,_,_,_,g,_,_,_,_,_,_,_,_,⟨hg,hg',_⟩,_⟩ :=
    reduced_obstruction hu hn (by decide : 2 ≤ 3) hf
  omega

/-- Each symmetric triple projection satisfies all cuts with denominator four. -/
theorem quarters (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 4 (used U) := by
  by_contra hf
  obtain ⟨_,_,_,_,_,_,_,g,_,_,_,_,_,_,_,_,⟨_,hg,_⟩,hev,_⟩ :=
    reduced_obstruction hu hn (by decide : 2 ≤ 4) hf
  exact Nat.not_le_of_lt hg (hev (by decide)).1

#print axioms quarters
#print axioms small_gap_round
#print axioms thirds
end
end HalfCuts
