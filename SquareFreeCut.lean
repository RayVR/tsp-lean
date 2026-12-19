import BipartiteRatio

/-!
# Long cuts in 4-regular bipartite graphs with no squares

Each 4-regular bipartite graph with no squares and a maximum of 26 vertices obeys the long-cut bound.
For a cut with two or more vertices on each side, the smaller side has a maximum of 13 vertices.
The bipartition divides this side into two parts with sizes `a ≤ b` and `a ≤ 6`.
Two distinct vertices in the smaller part have at most one common neighbor. Two common neighbors would give a square.
This count limits the internal edges and gives the long-cut bound, which gives the finite tour bound from `bipartite_four_regular_graph_ratio`.
-/

namespace CutParityLaw

open Finset FractionalCuts TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem cut_edges_compl {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    ((Sᶜ ×ˢ Sᶜᶜ).filter fun p => G.Adj p.1 p.2).card =
      ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.symm hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [mem_filter, mem_product, compl_compl]
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.symm hp.2⟩

private theorem bipartite_cut_degree_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (S : Finset V) :
    ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card +
      2 * (((S.filter fun v => col v = false) ×ˢ
        (S.filter fun v => col v = true)).filter fun p => G.Adj p.1 p.2).card =
      4 * S.card := by
  let L : Finset V := S.filter fun v => col v = false
  let R : Finset V := S.filter fun v => col v = true
  have hdisj : Disjoint L R := by
    rw [disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : L ∪ R = S := by
    ext v
    simp only [L, R, mem_union, mem_filter]
    cases col v <;> simp
  have hdeg : (∑ u ∈ S, ∑ v ∈ (univ : Finset V), if G.Adj u v then 1 else 0) = 4 * S.card := by
    have hrow : ∀ u ∈ S, (∑ v ∈ (univ : Finset V), if G.Adj u v then 1 else 0) = 4 := by
      intro u _
      rw [← card_filter]
      have hf : (univ.filter fun v => G.Adj u v) = G.neighborFinset u := by
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      rw [hf, SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg u
    rw [sum_congr rfl hrow, sum_const, smul_eq_mul, mul_comm]
  have hsplit :
      (∑ u ∈ S, ∑ v ∈ (univ : Finset V), if G.Adj u v then 1 else 0) =
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) +
          (∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (sum_add_sum_compl S (fun v => if G.Adj u v then 1 else 0)).symm
  have hcut :
      (∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) =
        ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
    rw [card_filter, sum_product]
  have hLL : (∑ u ∈ L, ∑ v ∈ L, if G.Adj u v then 1 else 0) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hcu : col u = false := (mem_filter.mp hu).2
    have hcv : col v = false := (mem_filter.mp hv).2
    have hnadj : ¬ G.Adj u v := fun hadj => hcol u v hadj (hcu.trans hcv.symm)
    simp [hnadj]
  have hRR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hcu : col u = true := (mem_filter.mp hu).2
    have hcv : col v = true := (mem_filter.mp hv).2
    have hnadj : ¬ G.Adj u v := fun hadj => hcol u v hadj (hcu.trans hcv.symm)
    simp [hnadj]
  have hLR :
      (∑ u ∈ L, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
        ((L ×ˢ R).filter fun p => G.Adj p.1 p.2).card := by
    rw [card_filter, sum_product]
  have hRL :
      (∑ u ∈ R, ∑ v ∈ L, if G.Adj u v then 1 else 0) =
        ((L ×ˢ R).filter fun p => G.Adj p.1 p.2).card := by
    rw [sum_comm]
    have hsym : (∑ u ∈ L, ∑ v ∈ R, if G.Adj v u then 1 else 0) =
        ∑ u ∈ L, ∑ v ∈ R, if G.Adj u v then 1 else 0 :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp [G.adj_comm]
    rw [hsym, hLR]
  have hint :
      (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) =
        2 * ((L ×ˢ R).filter fun p => G.Adj p.1 p.2).card := by
    rw [← hunion, sum_union hdisj]
    have hLsplit :
        (∑ u ∈ L, ∑ v ∈ L ∪ R, if G.Adj u v then 1 else 0) =
          (∑ u ∈ L, ∑ v ∈ L, if G.Adj u v then 1 else 0) +
            (∑ u ∈ L, ∑ v ∈ R, if G.Adj u v then 1 else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_union hdisj
    have hRsplit :
        (∑ u ∈ R, ∑ v ∈ L ∪ R, if G.Adj u v then 1 else 0) =
          (∑ u ∈ R, ∑ v ∈ L, if G.Adj u v then 1 else 0) +
            (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_union hdisj
    rw [hLsplit, hRsplit, hLL, hRR, hLR, hRL]
    omega
  rw [hsplit, hint, hcut] at hdeg
  dsimp only [L, R] at hdeg
  omega

omit [Fintype V] in
private theorem card_offDiag_eq_mul_pred (A : Finset V) :
    A.offDiag.card = A.card * (A.card - 1) := by
  rw [offDiag_card, Nat.mul_sub, Nat.mul_one]

omit [Fintype V] in
private theorem square_free_pair_sum_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsq : ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ → False)
    (L R : Finset V) :
    (∑ v ∈ R, (L.filter fun u => G.Adj u v).card *
      ((L.filter fun u => G.Adj u v).card - 1)) ≤ L.card * (L.card - 1) := by
  let N : V → Finset V := fun v => L.filter fun u => G.Adj u v
  have hdisj : (R : Set V).PairwiseDisjoint fun v => (N v).offDiag := by
    intro v₁ _ v₂ _ hvne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [N, mem_offDiag, mem_filter] at hp₁ hp₂
    exact hsq p.1 p.2 v₁ v₂ hp₁.2.2 hvne hp₁.1.2 hp₂.1.2 hp₁.2.1.2 hp₂.2.1.2
  have hsub : R.biUnion (fun v => (N v).offDiag) ⊆ L.offDiag := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨v, _, hvp⟩
    simp only [N, mem_offDiag, mem_filter] at hvp ⊢
    exact ⟨hvp.1.1, hvp.2.1.1, hvp.2.2⟩
  calc
    (∑ v ∈ R, (N v).card * ((N v).card - 1))
        = ∑ v ∈ R, (N v).offDiag.card := sum_congr rfl fun v _ => (card_offDiag_eq_mul_pred (N v)).symm
    _ = (R.biUnion fun v => (N v).offDiag).card := (card_biUnion hdisj).symm
    _ ≤ L.offDiag.card := card_le_card hsub
    _ = L.card * (L.card - 1) := card_offDiag_eq_mul_pred L

private theorem two_mul_le_mul_pred_add_two (n : ℕ) : 2 * n ≤ n * (n - 1) + 2 := by
  rcases n with _ | _ | k
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

private theorem four_mul_le_mul_pred_add_six (n : ℕ) : 4 * n ≤ n * (n - 1) + 6 := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

private theorem small_cut_bound_of_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hsq : ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ → False)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hS13 : S.card ≤ 13)
    (hpart : (S.filter fun v => col v = false).card ≤
      (S.filter fun v => col v = true).card) :
    12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
  let L : Finset V := S.filter fun v => col v = false
  let R : Finset V := S.filter fun v => col v = true
  let a : ℕ := L.card
  let b : ℕ := R.card
  let m : ℕ := S.card
  let e : ℕ := ((L ×ˢ R).filter fun p => G.Adj p.1 p.2).card
  let d : ℕ := ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card
  have hdisj : Disjoint L R := by
    rw [disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : L ∪ R = S := by
    ext v
    simp only [L, R, mem_union, mem_filter]
    cases col v <;> simp
  have hab : a + b = m := by
    simpa [a, b, m, hunion] using (card_union_of_disjoint hdisj).symm
  have hd : d + 2 * e = 4 * m := bipartite_cut_degree_sum hreg col hcol S
  have he_le : e ≤ a * b :=
    (card_filter_le _ _).trans (by rw [card_product])
  have he_sum : e = ∑ v ∈ R, (L.filter fun u => G.Adj u v).card := by
    calc
      e = ∑ p ∈ L ×ˢ R, if G.Adj p.1 p.2 then 1 else 0 := card_filter _ _
      _ = ∑ u ∈ L, ∑ v ∈ R, if G.Adj u v then 1 else 0 := sum_product _ _ _
      _ = ∑ v ∈ R, ∑ u ∈ L, if G.Adj u v then 1 else 0 := sum_comm
      _ = ∑ v ∈ R, (L.filter fun u => G.Adj u v).card :=
        sum_congr rfl fun v _ => (card_filter _ _).symm
  have hpair :
      (∑ v ∈ R, (L.filter fun u => G.Adj u v).card *
        ((L.filter fun u => G.Adj u v).card - 1)) ≤ a * (a - 1) :=
    square_free_pair_sum_le hsq L R
  have h2e : 2 * e ≤ a * (a - 1) + 2 * b := by
    calc
      2 * e = ∑ v ∈ R, 2 * (L.filter fun u => G.Adj u v).card := by
        rw [he_sum, mul_sum]
      _ ≤ ∑ v ∈ R, ((L.filter fun u => G.Adj u v).card *
            ((L.filter fun u => G.Adj u v).card - 1) + 2) :=
        sum_le_sum fun v _ => two_mul_le_mul_pred_add_two _
      _ = (∑ v ∈ R, (L.filter fun u => G.Adj u v).card *
            ((L.filter fun u => G.Adj u v).card - 1)) + 2 * b := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ ≤ a * (a - 1) + 2 * b := Nat.add_le_add_right hpair _
  have h4e : 4 * e ≤ a * (a - 1) + 6 * b := by
    calc
      4 * e = ∑ v ∈ R, 4 * (L.filter fun u => G.Adj u v).card := by
        rw [he_sum, mul_sum]
      _ ≤ ∑ v ∈ R, ((L.filter fun u => G.Adj u v).card *
            ((L.filter fun u => G.Adj u v).card - 1) + 6) :=
        sum_le_sum fun v _ => four_mul_le_mul_pred_add_six _
      _ = (∑ v ∈ R, (L.filter fun u => G.Adj u v).card *
            ((L.filter fun u => G.Adj u v).card - 1)) + 6 * b := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ ≤ a * (a - 1) + 6 * b := Nat.add_le_add_right hpair _
  have ha_le : a ≤ b := hpart
  have ha6 : a ≤ 6 := by omega
  have he_bound : e < m ∨ e + 6 ≤ 2 * m := by
    interval_cases a <;> omega
  rcases he_bound with hlt | hle6
  · right
    change 2 * m < d
    omega
  · left
    change 12 ≤ d
    omega

private theorem small_cut_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hsq : ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ → False)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hS13 : S.card ≤ 13) :
    12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
  obtain ⟨col, hcol⟩ := hbip
  by_cases hpart :
      (S.filter fun v => col v = false).card ≤ (S.filter fun v => col v = true).card
  · exact small_cut_bound_of_le hreg col hcol hsq S hS2 hS13 hpart
  · refine small_cut_bound_of_le hreg (fun v => !col v) ?_ hsq S hS2 hS13 ?_
    · intro u v huv heq
      exact hcol u v huv (by cases h1 : col u <;> cases h2 : col v <;> simp_all)
    · have hf : (S.filter fun v => (!col v) = false) = S.filter fun v => col v = true := by
        ext v
        simp only [mem_filter]
        cases col v <;> simp
      have ht : (S.filter fun v => (!col v) = true) = S.filter fun v => col v = false := by
        ext v
        simp only [mem_filter]
        cases col v <;> simp
      change (S.filter fun v => (!col v) = false).card ≤ (S.filter fun v => (!col v) = true).card
      rw [hf, ht]
      omega

/-- A 4-regular bipartite graph with no squares and a maximum of 26 vertices obeys the long-cut bound on edge counts. -/
theorem square_free_bipartite_long_cuts {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 26)
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hsq : ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ → False) :
    ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card := by
  intro S hS hSc
  by_cases hle : S.card ≤ 13
  · rcases small_cut_bound hreg hbip hsq S hS hle with h12 | hlt
    · exact Or.inl h12
    · exact Or.inr (Or.inl hlt)
  · have htot := card_add_card_compl S
    have hScle : Sᶜ.card ≤ 13 := by omega
    rcases small_cut_bound hreg hbip hsq Sᶜ hSc hScle with h12 | hlt
    · rw [cut_edges_compl] at h12
      exact Or.inl h12
    · rw [cut_edges_compl] at hlt
      exact Or.inr (Or.inr hlt)

/-- A 4-regular bipartite graph with no squares and a maximum of 26 vertices obeys the finite tour bound on its half-integral point. -/
theorem square_free_bipartite_four_regular_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 26)
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hsq : ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ → False)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c (halfGraphPoint G) :=
  bipartite_four_regular_graph_ratio hreg hbip
    (square_free_bipartite_long_cuts hcard hreg hbip hsq) r c hsym hz ht

#print axioms square_free_bipartite_long_cuts
#print axioms square_free_bipartite_four_regular_ratio

end
end CutParityLaw
