import MedianErrors

/-!
# Remainders at a node on a path
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B C W : Finset V} {f : V → V → V → ℝ}

/-- The active labels increase the weight by at most their number plus the slack. -/
private theorem more_inside (hu : TripleWeights U)
    (h : Disjoint A W) (h' : large (A ∪ W)) :
    weigh U (contained (A ∪ W) - contained A) ≤ W.card + shoreSlack U A := by
  have hl := weigh_contained hu h'
  rw [card_union_of_disjoint h,Nat.cast_add] at hl
  rw [map_sub]
  unfold shoreSlack
  linarith

omit [Fintype V] in
private theorem two_sides_cost {a b c : V}
    (ha : Disjoint A W) (hc : Disjoint C W)
    (hcov : hits A a b c + hits C a b c + hits B a b c = 3)
    (hn : 0 ≤ f a b c)
    (he : 0 < hits W a b c → hits A a b c ≤ 1 → hits C a b c ≤ 1 → 1 ≤ f a b c)
    (h₂ : hits B a b c = 3 → hits W a b c = 2 → 2 ≤ f a b c) :
    (hits W a b c : ℝ) ≤
      ((contained (A ∪ W) - contained A) + (contained (C ∪ W) - contained C) + f) a b c := by
  simp only [Pi.add_apply,Pi.sub_apply,contained,hits_union_add ha,hits_union_add hc]
  have h₁ := hits_disjoint ha a b c
  have h₃ := hits_disjoint hc a b c
  have hw := hits_range W a b c
  by_cases h0 : hits W a b c = 0
  · simpa [h0] using hn
  have hk : 0 < hits W a b c := by omega
  rw [if_neg (show hits A a b c ≠ 3 by omega),if_neg (show hits C a b c ≠ 3 by omega)]
  by_cases hA : 2 ≤ hits A a b c
  · rw [if_pos (show hits A a b c + hits W a b c = 3 by omega),
      show hits W a b c = 1 by omega]
    split <;> norm_num <;> linarith
  by_cases hC : 2 ≤ hits C a b c
  · rw [if_pos (show hits C a b c + hits W a b c = 3 by omega),
      show hits W a b c = 1 by omega]
    split <;> norm_num <;> linarith
  have h := he hk (by omega) (by omega)
  by_cases h3 : hits W a b c = 3
  · rw [if_pos (show hits A a b c + hits W a b c = 3 by omega),
      if_pos (show hits C a b c + hits W a b c = 3 by omega),h3]
    norm_num
    linarith
  by_cases hw1 : hits W a b c = 1
  · rw [hw1]
    split_ifs <;> norm_num <;> linarith
  have hw2 : hits W a b c = 2 := by omega
  rw [hw2]
  split_ifs <;> norm_num <;> first | linarith | linarith [h₂ (by omega) hw2]

/-- At an interior node on a path, the slack of each incident shore contributes to the bound. -/
theorem line_cell (hu : TripleWeights U) (ha : large A) (hc : large C)
    (hd : Disjoint A C) (hcov : A ∪ C = Bᶜ) (hw : W ⊆ B)
    (hn : ∀ a b c, 0 ≤ f a b c)
    (he : ∀ a b c, 0 < hits W a b c → hits A a b c ≤ 1 → hits C a b c ≤ 1 → 1 ≤ f a b c)
    (h₂ : ∀ a b c, hits B a b c = 3 → hits W a b c = 2 → 2 ≤ f a b c) :
    (W.card : ℝ) ≤ weigh U f + (shoreSlack U A + shoreSlack U C) := by
  have hcw : Disjoint (A ∪ C) W :=
    disjoint_left.mpr fun i hi hi' => mem_compl.mp (hcov ▸ hi) (hw hi')
  obtain ⟨ha',hc'⟩ := disjoint_union_left.mp hcw
  have hlarge (X Y : Finset V) (hx : large X) (hy : large Y)
      (hd' : Disjoint X Y) (hy' : Disjoint Y W) : large (X ∪ W) := by
    refine ⟨hx.1.trans (card_le_card subset_union_left),hy.1.trans (card_le_card ?_)⟩
    exact fun i hi => mem_compl.mpr (disjoint_left.mp (disjoint_union_right.mpr ⟨hd'.symm,hy'⟩) hi)
  have hh : weigh U (fun a b c => (hits W a b c : ℝ)) ≤
      weigh U ((contained (A ∪ W) - contained A) + (contained (C ∪ W) - contained C) + f) := by
    apply weigh_le hu
    intro a b c
    refine two_sides_cost ha' hc' ?_ (hn a b c) (he a b c) (h₂ a b c)
    rw [← hits_union_add hd,hcov,hits_compl]
  rw [weigh_hits hu,map_add,map_add] at hh
  linarith [more_inside hu ha' (hlarge A C ha hc hd hc'),
    more_inside hu hc' (hlarge C A hc ha hd.symm ha')]


#print axioms line_cell
end
end HalfCuts
