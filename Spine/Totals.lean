import Spine.Edges
import Spine.Assignment

/-!
# The edge totals of three walks
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

open RailFold FractionalCuts CutObjectives

variable {I : Type} [Fintype I] [LinearOrder I] (L : I → ℕ)
    {Q P : I → Contact I} {U W : Fin 3 → I → ℕ} {k : I}

theorem triple_cost (h : Rows Q P U W k) (c : BlockCity L → BlockCity L → ℝ) :
    (∑ r, ∑ e, (usage L Q P (U r) (W r) e : ℝ) *
        c (graph L Q P e).1 (graph L Q P e).2) +
      2 * c (tip L (P k).1) (tip L (P k).2) =
      2 * (∑ j, c (tip L (Q j).1) (tip L (Q j).2)) +
      2 * (∑ j, c (tip L (P j).1) (tip L (P j).2)) +
      4 * (∑ t, c (run L t).1 (run L t).2) := by
  rw [sum_comm]
  simp only [← sum_mul,← Nat.cast_sum]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hm j : (∑ r, usage L Q P (U r) (W r) (.inl j)) = 2 := h.main j
  have hx j : (∑ r, usage L Q P (U r) (W r) (.inr (.inl j))) =
      if j = k then 0 else 2 := h.extra j
  have hi (t : Steps L) : (∑ r, usage L Q P (U r) (W r) (.inr (.inr t))) = 4 := h.visits t.1
  simp only [hm,hx,hi,graph,pack,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,contact]
  push_cast
  have hs (f : I → ℝ) : (∑ j, (if j = k then 0 else (2 : ℝ)) * f j) + 2 * f k =
      2 * (∑ j, f j) := by
    rw [← add_sum_erase _ _ (mem_univ k),← add_sum_erase univ f (mem_univ k)]
    simp only [if_pos,zero_mul,zero_add,mul_add,mul_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1]
  rw [←hs (fun j => c (tip L (P j).1) (tip L (P j).2)),mul_sum,mul_sum]
  ring

/-- Apply a symmetric cost table to the grid point. -/
theorem grid_price {E : Type} [Fintype E] {q : ℕ} {a b : E → I × Bool}
    {y : BlockCity L → BlockCity L → ℝ}
    (he : ∀ u v, (q:ℝ) * y u v =
      (∑ e, edgeInd (tip L (a e)) (tip L (b e)) u v) +
        (q:ℝ) * (∑ i, pathPart (blockPath L i) u v))
    {c : BlockCity L → BlockCity L → ℝ} (hs : ∀ u v, c u v = c v u) :
    q * objective c y = (∑ e, c (tip L (a e)) (tip L (b e))) +
      q * (∑ t, c (run L t).1 (run L t).2) := by
  rw [objective_comm,← objective_mul]
  simp only [he,pathPart,objective_add,CutObjectives.objective_sum,objective_mul,objective_edge_value hs]
  rw [Fintype.sum_sigma]
  rfl

omit [LinearOrder I] in
theorem add_price {q : ℕ} {E : Type} [Fintype E] (A B : Fin q × I ≃ E)
    (w : E → ℝ) (d : ℝ) (price : Fin q → Fin 3 → ℝ) (saving : Fin q → ℝ)
    (hp : ∀ r, (∑ j, price r j) + 2 * saving r =
      2 * (∑ i, w (A (r,i))) + 2 * (∑ i, w (B (r,i))) + 4 * d) :
    (∑ r, ∑ j, price r j) + 2 * (∑ r, saving r) = 4 * ((∑ e, w e) + q * d) := by
  rw [mul_sum, ← sum_add_distrib]
  simp only [hp,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have sum (T : Fin q × I ≃ E) : (∑ r, ∑ i, w (T (r,i))) = ∑ e, w e := by
    simpa only [Fintype.sum_prod_type] using T.sum_comp w
  rw [sum A,sum B]
  ring

end
end Spine

/-!
# A list with one omitted double for each set of three walks
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

open RailFold FractionalCuts CutObjectives

variable {I E : Type} [Fintype I] [LinearOrder I] [BoundedOrder I] [Nontrivial I]
    [Fintype E] [DecidableEq E] (L : I → ℕ) {y : BlockCity L → BlockCity L → ℝ}

/-- The identity holds for all symmetric costs. Edge indicators are one example. -/
theorem assign_walks (q : ℕ) (a b : E → I × Bool)
    (halt : ∀ e, (a e).1 < (b e).1)
    (ha : ∀ i, (univ.filter fun e => (a e).1 = i).card =
      if i = ⊥ then 2 * q else if i = ⊤ then 0 else q)
    (hb : ∀ i, (univ.filter fun e => (b e).1 = i).card =
      if i = ⊥ then 0 else if i = ⊤ then 2 * q else q)
    (hp : ∀ p : I × Bool,
      (univ.filter fun e => a e = p).card + (univ.filter fun e => b e = p).card = q)
    (he : ∀ u v, (q:ℝ) * y u v =
      (∑ e, edgeInd (tip L (a e)) (tip L (b e)) u v) +
        (q:ℝ) * (∑ i, pathPart (blockPath L i) u v)) :
    ∃ (g : Fin q → I ⊕ I ⊕ Steps L → BlockCity L × BlockCity L)
      (m : Fin q → Fin 3 → I ⊕ I ⊕ Steps L → ℕ) (s : Fin q → BlockCity L × BlockCity L),
      (∀ r j, Row (g r) (m r j)) ∧ (∀ r, (s r).1 ≠ (s r).2) ∧
      ∀ c : BlockCity L → BlockCity L → ℝ, (∀ u v, c u v = c v u) →
        (∑ r, ∑ j, ∑ e, (m r j e : ℝ) * c (g r e).1 (g r e).2) +
            2 * (∑ r, c (s r).1 (s r).2) = 4 * (q * objective c y) := by
  obtain ⟨A,B,σ,hA,hB,hT,hL,hF,hC⟩ := assignment q a b halt ha hb hp
  let Q (r : Fin q) (j : I) : Contact I := (a (A (r,j)),b (A (r,j)))
  let P (r : Fin q) (j : I) : Contact I := (a (B (r,j)),b (B (r,j)))
  have hq (r j) : (Q r j).1.1 < (Q r j).2.1 := halt _
  have hp' (r j) : (P r j).1.1 < (P r j).2.1 := halt _
  choose U W k hr hk using fun r => three_rows (σ r) (hq r) (hp' r) (hA r) (hT r)
    (hB r) (hL r) (hF r) (hC r)
  refine ⟨fun r => graph L (Q r) (P r),fun r j => usage L (Q r) (P r) (U r j) (W r j),
    fun r => contact L (P r (k r)),fun r => walk L (Q r) (P r) (hr r)
      (hq r) (hp' r) (hA r) (hB r) (hk r),fun r h => ?_,?_⟩
  · exact (hp' r (k r)).ne (congrArg Sigma.fst h)
  intro c hs
  rw [grid_price L he hs]
  apply add_price A B (fun e => c (tip L (a e)) (tip L (b e))) _
  exact fun r => triple_cost L (hr r) c

#print axioms assign_walks

end
end Spine

/-!
# A walk list for each grid and a strict metric estimate
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

open RailFold FractionalCuts CutObjectives Subdivision TSPRealTours TourCertificate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}
  {g : Fin q → E → V × V} {m : Fin q → Fin 3 → E → ℕ} {s : Fin q → V × V}
  {y : V → V → ℝ}

variable (h : ∀ r j, Row (g r) (m r j))
    (hp : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∑ r, ∑ j, ∑ e, (m r j e : ℝ) * c (g r e).1 (g r e).2) +
        2 * (∑ r, c (s r).1 (s r).2) = 4 * (q * objective c y))

include h

/-- The inequalities on the edge indicators give a common walk list. -/
theorem budget_bound (he : ∀ u v, (∑ r, ∑ j, ∑ e, (m r j e : ℝ) *
      edgeInd u v (g r e).1 (g r e).2) ≤ 4 * (q * y u v)) : WalkBudget y q := by
  let N (t : Fin q × Fin 3) (u v : V) :=
    ∑ e, m t.1 t.2 e * edgeUse u v (g t.1 e).1 (g t.1 e).2
  let T : Fin (3*q) ≃ Fin q × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨N ∘ T,?_,?_,?_⟩
  · intro j u v
    simp only [Function.comp_apply,N,edgeUse_comm u v]
  · intro j z hz
    simp only [Function.comp_apply]
    rcases T j with ⟨r,i⟩
    have he : railCut (N (r,i)) z = ∑ e, if z (g r e).1 ≠ z (g r e).2 then m r i e else 0 := by
      unfold N
      rw [railCut_edge_sum (fun e => (g r e).1) (fun e => (g r e).2)]
      apply sum_congr rfl
      intro e _
      cases z (g r e).1 <;> cases z (g r e).2 <;> simp
    rw [he]
    exact (row_iff _ _).mp (h r i) z hz
  intro u v
  change ((∑ j, N (T j) u v : ℕ) : ℝ) ≤ _
  rw [T.sum_comp (fun t => N t u v),Fintype.sum_prod_type]
  rw [mul_assoc]
  exact le_trans (by simp [N,edgeInd,edgeUse]) (he u v)

include hp

/-- Use the identity on edge indicators. Keep all the walks. -/
theorem budget (hy : SubtourFeasible y) : WalkBudget y q := by
  apply budget_bound h
  intro u v
  have hc := hp (edgeInd u v) (edgeInd_symm u v)
  rw [objective_edge_value hy.symm] at hc
  have hn : 0 ≤ ∑ r, edgeInd u v (s r).1 (s r).2 :=
    sum_nonneg (fun r _ => edgeInd_nonneg _ _ _ _)
  apply le_trans _ (le_of_eq hc)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) hn)
  exact le_rfl

/-- Apply the same identity to the metric. Select a walk of at most the mean cost. -/
theorem cheap [Nontrivial V] (hq : 0 < q) (hs : ∀ r, (s r).1 ≠ (s r).2)
    (u : V) {c : V → V → ℝ} (cs : ∀ i j, c i j = c j i)
    (cd : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (δ : ℝ) (cl : ∀ i j, i ≠ j → δ ≤ c i j) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ (4/3) * objective c y - (2/3) * δ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let d (r : Fin q) (j : Fin 3) := ∑ e, (m r j e : ℝ) * c (g r e).1 (g r e).2
  let b := (4/3) * objective c y - (2/3) * δ
  have hl : (q : ℝ) * δ ≤ ∑ r, c (s r).1 (s r).2 := by
    simpa using sum_le_sum (s := univ) (fun r _ => cl _ _ (hs r))
  have hu : (∑ r, ∑ j, d r j) ≤ ∑ _ : Fin q, ∑ _ : Fin 3, b := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b d
    push_cast
    linarith only [hp c cs,hl]
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le univ_nonempty hu
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hr
  obtain ⟨l,ht,ha⟩ := counted_tour (g r) (m r j) (h r j).even (h r j).conn u
  exact ⟨l,ht,(ha c cs cd ct).trans hj⟩

#print axioms budget
#print axioms cheap

end
end Spine
