import FactorSwaps.SixWeights

/-!
# The four new vertices on a short return

Exchange colors zero and one on a cycle of length at most eight.
A six-cycle in colors zero and two loses the edge at the chosen vertex.
The new cycle contains the old one. Its extra vertices form pairs of color two.
Together with the ends of the lost edge they form pairs of the new color zero.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y : Finset E} {A B P T : Finset V} {u v : V}
    {k l : E → Fin 4} {e : E}

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Closed.diff (ha : Closed g X A) (hb : Closed g X B) : Closed g X (A \ B) := by
  intro j hj
  simp only [mem_sdiff,ha j hj,hb j hj]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Closed.inter (ha : Closed g X A) (hb : Closed g X B) : Closed g X (A ∩ B) := by
  intro j hj
  simp only [mem_inter,ha j hj,hb j hj]

omit [Fintype V] in
theorem closed_match (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k) (i : Fin 4)
    (hc : Closed g (edges k i) A) :
    A.card = 2 * (edges k i ∩ inside g A).card := by
  have hz : edges k i ∩ border g A = ∅ := eq_empty_iff_forall_not_mem.mpr fun _ he =>
    (mem_border.mp (mem_inter.mp he).2) (hc _ (mem_inter.mp he).1)
  simpa [hz] using degree_one hl hp i A

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem closed_zero_first (ha : Closed g (firstPair k) A) : Closed g (edges k 0) A :=
  fun _ hj => ha _ (first_iff.mpr (.inl (mem_filter.mp hj).2))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem closed_zero_next (hb : Closed g (nextPair k) B) : Closed g (edges k 0) B :=
  fun _ hj => hb _ (next_iff.mpr (.inl (mem_filter.mp hj).2))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem closed_two_next (hb : Closed g (nextPair k) B) : Closed g (edges k 2) B :=
  fun _ hj => hb _ (next_iff.mpr (.inr (mem_filter.mp hj).2))

/-- The two original cycles have exactly the ends of the common edge in common. -/
theorem Girth.short_inter (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : Closed g (firstPair k) A) (hb : Closed g (nextPair k) B)
    (h8 : A.card ≤ 8) (h6 : B.card ≤ 6) (hv : v ∈ A) (hw : v ∈ B) :
    (A ∩ B).card = 2 := by
  have h := hg.half_outside hl hp ha h8 (closed_two_next hb)
  have he := closed_match hl hp 0 ((closed_zero_first ha).inter (closed_zero_next hb))
  have hn := card_pos.mpr (show (A ∩ B).Nonempty from ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩)
  omega

theorem color_two_fixed (g : E → V × V) (v : V) (k : E → Fin 4) :
    edges (exchange g v k) 2 = edges k 2 := by
  ext j
  simp only [edges,mem_filter,mem_univ,true_and,exchange]
  split
  · generalize k j = x
    revert x
    decide
  rfl

/-- If the return has length at most ten, at most four vertices are new. -/
theorem Girth.return_set (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : (cell g (firstPair k) v).card ≤ 8)
    (hb : (cell g (nextPair k) v).card ≤ 6)
    (hr : (cell g (nextPair (exchange g v k)) v).card ≤ 10) :
    let P := cell g (firstPair k) v ∩ cell g (nextPair k) v
    ∃ T, P ⊆ T ∧ T.card ≤ 6 ∧ Closed g (edges (exchange g v k) 0) T ∧
      Closed g (edges k 2) (T \ P) := by
  let A := cell g (firstPair k) v
  let B := cell g (nextPair k) v
  let R := cell g (nextPair (exchange g v k)) v
  intro P
  have ca : Closed g (firstPair k) A := cell_closed _ _ _
  have cb : Closed g (nextPair k) B := cell_closed _ _ _
  have cr : Closed g (nextPair (exchange g v k)) R := cell_closed _ _ _
  have hpc : P.card = 2 :=
    hg.short_inter hl hp ca cb ha hb (mem_cell _ _ _) (mem_cell _ _ _)
  obtain ⟨a,_,hs,hk⟩ := hp v
  have he : a 0 ∈ star g v := hs ▸ mem_image_of_mem a (mem_univ 0)
  have heA := cell_edge (X := firstPair k) hl he (first_iff.mpr (.inl (hk 0)))
  have heB := cell_edge (X := nextPair k) hl he (next_iff.mpr (.inl (hk 0)))
  have hsub : B ⊆ R := by
    refine hg.retain (e := a 0) (next_two hl hp) cb hb cr (mem_cell _ _ _) (mem_cell _ _ _)
      fun j hj hn => six_common hg hl hp ca cb ha hb j (a 0) ?_ hj heA heB
    exact lost_edge (mem_inter.mp hj).1 hn
  have hb6 : 6 ≤ B.card := hg.lower (next_two hl hp) ⟨v,mem_cell _ _ _⟩ cb
  have hrest : Closed g (edges (exchange g v k) 0) (B \ A) := by
    intro j hj
    have h0 : exchange g v k j = 0 := (mem_filter.mp hj).2
    have hj' : j ∈ firstPair k := by
      rw [← exchange_first g v k]
      exact first_iff.mpr (.inl h0)
    by_cases hv : (g j).1 ∈ A
    · simp [hv,(ca j hj').mp hv]
    have hc : k j = 0 := by rwa [exchange,if_neg hv] at h0
    simp only [mem_sdiff,ca j hj',cb j (next_iff.mpr (.inl hc))]
  refine ⟨R \ (B \ A),?_,?_,(closed_zero_next cr).diff hrest,?_⟩
  · exact fun i hi => mem_sdiff.mpr ⟨hsub (mem_inter.mp hi).2,
      fun h => (mem_sdiff.mp h).2 (mem_inter.mp hi).1⟩
  · have h₁ := card_sdiff_add_card_eq_card
      (show B \ A ⊆ R from sdiff_subset.trans hsub)
    have h₂ : (B \ A).card + P.card = B.card := by
      change _ + (A ∩ B).card = _
      rw [inter_comm]
      exact card_sdiff_add_card_inter B A
    change R.card ≤ 10 at hr
    omega
  have hT : (R \ (B \ A)) \ P = R \ B := by
    ext x
    rw [show P = A ∩ B from rfl]
    by_cases h : x ∈ A <;> simp [h]
  rw [hT]
  have hc := closed_two_next cr
  rw [color_two_fixed] at hc
  exact hc.diff (closed_two_next cb)

#print axioms Girth.return_set

end
end RailBridge.FactorSwap
