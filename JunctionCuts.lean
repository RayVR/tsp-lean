import RailJunction

/-!
# Four-edge connectivity of the rail junction graph

Each split triangle adds two boundary edges.
Each segment with different endpoint colors adds two boundary edges.
If a cut has less than four boundary edges, the map is constant.
-/

namespace RailJunction

open Finset RailBridge

private def triCost (a b c : Bool) : ℕ :=
  jump b c + jump c a + jump a b

private def path0 : List V := [1, 12, 13, 14, 15, 16, 17, 4]

private def path1 : List V := [2, 18, 19, 20, 21, 22, 23, 5]

private lemma triCost_cases (a b c : Bool) :
    (triCost a b c = 0 ∧ a = b ∧ b = c) ∨ triCost a b c = 2 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma triCost_eq_zero {a b c : Bool} (h1 : a = b) (h2 : b = c) :
    triCost a b c = 0 := by
  subst h1
  subst h2
  cases a <;> decide

private lemma jump_eq_zero {a b : Bool} (h : jump a b = 0) : a = b := by
  cases a <;> cases b <;> simp_all [jump]

private lemma jump_eq_ite (a b : Bool) : jump a b = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> rfl

private lemma jump_head_last_le (f : V → Bool) (L : List V) (hL : L ≠ []) :
    jump (f (L.head hL)) (f (L.getLast hL)) ≤ PathSubtour.listCut f L := by
  by_cases h : f (L.head hL) = f (L.getLast hL)
  · simp [jump, h]
  · simpa [jump, h] using PathSubtour.one_le_listCut_of_head_ne_last f L hL h

private lemma jump_path0_le (f : V → Bool) :
    jump (f 1) (f 4) ≤ PathSubtour.listCut f path0 :=
  jump_head_last_le f path0 (by decide)

private lemma jump_path1_le (f : V → Bool) :
    jump (f 2) (f 5) ≤ PathSubtour.listCut f path1 :=
  jump_head_last_le f path1 (by decide)

private lemma eq_head_of_listCut_le_one (f : V → Bool) (L : List V) (hL : L ≠ [])
    (heq : f (L.head hL) = f (L.getLast hL)) (hcut : PathSubtour.listCut f L ≤ 1) :
    ∀ z ∈ L, f z = f (L.head hL) := by
  intro z hz
  by_contra hne
  have h2 := PathSubtour.two_le_listCut_of_mem_ne_head f L hL heq ⟨z, hz, hne⟩
  omega

private lemma sum_triangle_eq (f : V → Bool) :
    (∑ i : Fin 12, jump (f (triangle i).1) (f (triangle i).2)) =
      triCost (f 0) (f 1) (f 2) + triCost (f 3) (f 4) (f 5) +
      triCost (f 6) (f 7) (f 8) + triCost (f 9) (f 10) (f 11) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, triangle, triCost,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  omega

private lemma sum_long0_eq (f : V → Bool) :
    (∑ j : Fin 7, jump (f (long 0 j).1) (f (long 0 j).2)) =
      PathSubtour.listCut f path0 := by
  simp [Fin.sum_univ_succ, long, path0, PathSubtour.listCut, jump_eq_ite]

private lemma sum_long1_eq (f : V → Bool) :
    (∑ j : Fin 7, jump (f (long 1 j).1) (f (long 1 j).2)) =
      PathSubtour.listCut f path1 := by
  simp [Fin.sum_univ_succ, long, path1, PathSubtour.listCut, jump_eq_ite]

private lemma sum_short_eq (f : V → Bool) :
    (∑ i : Fin 4, jump (f (short i).1) (f (short i).2)) =
      jump (f 0) (f 9) + jump (f 3) (f 6) + jump (f 7) (f 10) + jump (f 8) (f 11) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, short,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  omega

private lemma sum_seg_eq (f : V → Bool) :
    (∑ s : Seg, jump (f (segment s).1) (f (segment s).2)) =
      jump (f 0) (f 9) + jump (f 3) (f 6) + jump (f 7) (f 10) + jump (f 8) (f 11) +
        PathSubtour.listCut f path0 + PathSubtour.listCut f path1 := by
  rw [Fintype.sum_sum_type]
  simp only [segment, Sum.elim_inl, Sum.elim_inr, Function.uncurry]
  rw [sum_short_eq, Fintype.sum_prod_type, Fin.sum_univ_two, sum_long0_eq, sum_long1_eq]
  omega

private lemma boundary_eq (f : V → Bool) :
    boundary ends f =
      triCost (f 0) (f 1) (f 2) + triCost (f 3) (f 4) (f 5) +
      triCost (f 6) (f 7) (f 8) + triCost (f 9) (f 10) (f 11) +
      2 * (jump (f 0) (f 9) + jump (f 3) (f 6) + jump (f 7) (f 10) + jump (f 8) (f 11) +
        PathSubtour.listCut f path0 + PathSubtour.listCut f path1) := by
  unfold boundary
  rw [Fintype.sum_sum_type]
  simp only [ends, Sum.elim_inl, Sum.elim_inr]
  rw [sum_triangle_eq f, Fintype.sum_prod_type]
  have hdouble :
      (∑ s : Seg, ∑ _ : Bool, jump (f (segment s).1) (f (segment s).2)) =
        2 * ∑ s : Seg, jump (f (segment s).1) (f (segment s).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Fintype.sum_bool, two_mul]
  rw [hdouble, sum_seg_eq f]

/-- Each nonconstant Boolean map on `V` has a boundary of four or more edges. -/
theorem four_cut (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary ends f := by
  by_contra hlt
  have hbd := boundary_eq f
  have ht0 := triCost_cases (f 0) (f 1) (f 2)
  have ht1 := triCost_cases (f 3) (f 4) (f 5)
  have ht2 := triCost_cases (f 6) (f 7) (f 8)
  have ht3 := triCost_cases (f 9) (f 10) (f 11)
  have hl0 := jump_path0_le f
  have hl1 := jump_path1_le f
  by_cases htri :
      triCost (f 0) (f 1) (f 2) + triCost (f 3) (f 4) (f 5) +
      triCost (f 6) (f 7) (f 8) + triCost (f 9) (f 10) (f 11) = 0
  · have h01 : f 0 = f 1 := by rcases ht0 with ⟨_, h, _⟩ | h <;> [exact h; omega]
    have h12 : f 1 = f 2 := by rcases ht0 with ⟨_, _, h⟩ | h <;> [exact h; omega]
    have h34 : f 3 = f 4 := by rcases ht1 with ⟨_, h, _⟩ | h <;> [exact h; omega]
    have h45 : f 4 = f 5 := by rcases ht1 with ⟨_, _, h⟩ | h <;> [exact h; omega]
    have h67 : f 6 = f 7 := by rcases ht2 with ⟨_, h, _⟩ | h <;> [exact h; omega]
    have h78 : f 7 = f 8 := by rcases ht2 with ⟨_, _, h⟩ | h <;> [exact h; omega]
    have h9a : f 9 = f 10 := by rcases ht3 with ⟨_, h, _⟩ | h <;> [exact h; omega]
    have hab : f 10 = f 11 := by rcases ht3 with ⟨_, _, h⟩ | h <;> [exact h; omega]
    have h69 : f 6 = f 9 := by
      have h710 : jump (f 7) (f 10) = jump (f 6) (f 9) := by rw [← h67, ← h9a]
      have h811 : jump (f 8) (f 11) = jump (f 6) (f 9) := by rw [← h78, ← h67, ← hab, ← h9a]
      exact jump_eq_zero (by omega)
    have h03 : f 0 = f 3 := by
      have hl0' : jump (f 0) (f 3) ≤ PathSubtour.listCut f path0 := by
        simpa only [← h01, ← h34] using hl0
      have hl1' : jump (f 0) (f 3) ≤ PathSubtour.listCut f path1 := by
        simpa only [← h12, ← h01, ← h45, ← h34] using hl1
      exact jump_eq_zero (by omega)
    have h06 : f 0 = f 6 := by
      have h09 : jump (f 0) (f 9) = jump (f 0) (f 6) := by rw [← h69]
      have h36 : jump (f 3) (f 6) = jump (f 0) (f 6) := by rw [← h03]
      exact jump_eq_zero (by omega)
    have hp0 : ∀ z ∈ path0, f z = f 1 :=
      eq_head_of_listCut_le_one f path0 (by decide)
        (by dsimp [path0]; rw [← h01, ← h34, h03]) (by omega)
    have hp1 : ∀ z ∈ path1, f z = f 2 :=
      eq_head_of_listCut_le_one f path1 (by decide)
        (by dsimp [path1]; rw [← h12, ← h01, ← h45, ← h34, h03]) (by omega)
    have hconst : ∀ v : V, f v = f 0 := by
      intro v
      fin_cases v
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact h03.symm
      · exact (h03.trans h34).symm
      · exact (h03.trans (h34.trans h45)).symm
      · exact h06.symm
      · exact (h06.trans h67).symm
      · exact (h06.trans (h67.trans h78)).symm
      · exact (h06.trans h69).symm
      · exact (h06.trans (h69.trans h9a)).symm
      · exact (h06.trans (h69.trans (h9a.trans hab))).symm
      · exact (hp0 12 (by decide)).trans h01.symm
      · exact (hp0 13 (by decide)).trans h01.symm
      · exact (hp0 14 (by decide)).trans h01.symm
      · exact (hp0 15 (by decide)).trans h01.symm
      · exact (hp0 16 (by decide)).trans h01.symm
      · exact (hp0 17 (by decide)).trans h01.symm
      · exact (hp1 18 (by decide)).trans (h01.trans h12).symm
      · exact (hp1 19 (by decide)).trans (h01.trans h12).symm
      · exact (hp1 20 (by decide)).trans (h01.trans h12).symm
      · exact (hp1 21 (by decide)).trans (h01.trans h12).symm
      · exact (hp1 22 (by decide)).trans (h01.trans h12).symm
      · exact (hp1 23 (by decide)).trans (h01.trans h12).symm
    obtain ⟨u, v, huv⟩ := hf
    exact huv ((hconst u).trans (hconst v).symm)
  · have htri2 :
        2 ≤ triCost (f 0) (f 1) (f 2) + triCost (f 3) (f 4) (f 5) +
          triCost (f 6) (f 7) (f 8) + triCost (f 9) (f 10) (f 11) := by
      rcases ht0 with ⟨h0, _⟩ | h0 <;> rcases ht1 with ⟨h1, _⟩ | h1 <;>
        rcases ht2 with ⟨h2, _⟩ | h2 <;> rcases ht3 with ⟨h3, _⟩ | h3 <;> omega
    have hs0 : f 0 = f 9 := jump_eq_zero (by omega)
    have hs1 : f 3 = f 6 := jump_eq_zero (by omega)
    have hs2 : f 7 = f 10 := jump_eq_zero (by omega)
    have hs3 : f 8 = f 11 := jump_eq_zero (by omega)
    have he0 : f 1 = f 4 := jump_eq_zero (by omega)
    have he1 : f 2 = f 5 := jump_eq_zero (by omega)
    rcases ht0 with ⟨h0, h01, h12⟩ | h0 <;>
      rcases ht1 with ⟨h1, h34, h45⟩ | h1 <;>
      rcases ht2 with ⟨h2, h67, h78⟩ | h2 <;>
      rcases ht3 with ⟨h3, h9a, hab⟩ | h3
    · omega
    · have h9a' : f 9 = f 10 :=
        hs0.symm.trans (h01.trans (he0.trans (h34.symm.trans (hs1.trans (h67.trans hs2)))))
      have hab' : f 10 = f 11 := hs2.symm.trans (h78.trans hs3)
      have := triCost_eq_zero h9a' hab'
      omega
    · have h67' : f 6 = f 7 :=
        hs1.symm.trans (h34.trans (he0.symm.trans (h01.symm.trans (hs0.trans (h9a.trans hs2.symm)))))
      have h78' : f 7 = f 8 := hs2.trans (hab.trans hs3.symm)
      have := triCost_eq_zero h67' h78'
      omega
    · omega
    · have h34' : f 3 = f 4 :=
        hs1.trans (h67.trans (hs2.trans (h9a.symm.trans (hs0.symm.trans (h01.trans he0)))))
      have h45' : f 4 = f 5 := he0.symm.trans (h12.trans he1)
      have := triCost_eq_zero h34' h45'
      omega
    · omega
    · omega
    · omega
    · have h01' : f 0 = f 1 :=
        hs0.trans (h9a.trans (hs2.symm.trans (h67.symm.trans (hs1.symm.trans (h34.trans he0.symm)))))
      have h12' : f 1 = f 2 := he0.trans (h45.trans he1.symm)
      have := triCost_eq_zero h01' h12'
      omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

#print axioms four_cut

end RailJunction
