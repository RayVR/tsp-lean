import ManyPairs.StarWalks

/-!
# Common tours for half-integral points with selected vertices
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

open TSPRealTours FractionalCuts

private theorem separate_of_price_mass (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hF : ∀ i, ∑ j ∈ F, graphPoint 4 g i j ≤ 1/2) :
    SeparateNeighbors g F := by
  intro r
  let L := (star g r).filter fun e => ∃ x ∈ F, x ≠ r ∧ e ∈ star g x
  have hle : (L.card : ℝ) ≤ ∑ e, ∑ j ∈ F, edgeInd (g e).1 (g e).2 r j := by
    have hcount : (L.card : ℝ) = ∑ e, if e ∈ L then (1 : ℝ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcount]
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ L
    · rw [if_pos he]
      obtain ⟨hr,x,hx,hne,hv⟩ := mem_filter.mp he
      have hp : edgeInd (g e).1 (g e).2 r x = 1 := by
        have hr' := (CycleMidpoint.star_iff hl).mp hr
        have hx' := (CycleMidpoint.star_iff hl).mp hv
        rcases hr' with ha|ha <;> rcases hx' with hb|hb
        · exact (hne (hb.symm.trans ha)).elim
        · simp [edgeInd,ha,hb,hne,hne.symm]
        · simp [edgeInd,ha,hb,hne,hne.symm]
        exact (hne (hb.symm.trans ha)).elim
      rw [← hp]
      exact single_le_sum (f := fun j => edgeInd (g e).1 (g e).2 r j) (fun _ _ => edgeInd_nonneg _ _ _ _) hx
    rw [if_neg he]
    exact sum_nonneg fun j _ => edgeInd_nonneg _ _ _ _
  have hf := hF r
  unfold graphPoint at hf
  rw [← mul_sum,sum_comm] at hf
  have hr : (L.card : ℝ) ≤ 1 := by norm_num at hf; linarith
  exact_mod_cast hr

#print axioms separate_of_price_mass

variable [Fintype V] [Nontrivial V] {x : V → V → ℝ}

/-- All metrics and vertex prices in the statement use the same list.
An edge of weight one permits any increase over the sum of the two prices. -/
theorem half_star_tours (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (F : Finset V)
    (hF : ∀ i, ∑ j ∈ F, x i j ≤ 1/2) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (3*q) → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ (b : ℝ) (p : V → ℝ), 0 ≤ b → (∀ v, p v ≤ b) → (∀ v ∉ F, p v = b) →
      (∀ i j, 0 < x i j → p i + p j ≤ c i j) →
      (∀ i j, x i j = 1/2 → c i j = p i + p j) →
      (∑ i, pathCost c o (l i) o) ≤ (q : ℝ) * (4 * objective c x - 4*b) := by
  classical
  obtain ⟨E,_,g,hg,hl,rfl⟩ := half_quartic hx hh
  have hs := separate_of_price_mass hl hF
  obtain ⟨_,L,h,hL⟩ := star_search hl hg.cuts hs (fun v _ => hg.degree v)
  obtain ⟨D,hd,hr,hm,q,hq,X,he,hh,hf⟩ := h.star_law hl hg.cuts F (fun v _ => hg.degree v) hL
  choose l ht hcost using fun i => parity_completion_tour o (he i) (hh i)
  refine ⟨q,hq,l,ht,?_⟩
  intro c cs cz ct b p hb hp hout hlo hhi
  let w (e : E) := c (g e).1 (g e).2
  have hsingle : (∑ e ∈ singles L, w e) =
      ∑ e ∈ singles L, (p (g e).1 + p (g e).2) := by
    apply sum_congr rfl
    intro e he
    apply hhi
    by_contra hn
    obtain ⟨d,hde,hd⟩ := parallel_copy hl hn
    exact h.single_no_parallel he ⟨d,by rw [h.covers_all]; exact mem_univ _,hde,hd⟩
  have hdle : (∑ e ∈ D, (p (g e).1 + p (g e).2)) ≤ ∑ e ∈ D, w e :=
    sum_le_sum fun e _ => hlo _ _ (positive_copy (k := 4) hl e)
  refine ((sum_le_sum fun i _ => hcost i c cs cz ct).trans_eq
    (search_price hd w (fun e _ => hf e))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [graphPoint_cost _ _ _ cs,hsingle]
  push_cast
  have hprice := star_price_reserve hr hm p hb hp hout hl
  unfold w at *
  linarith only [hdle,hprice]

#print axioms half_star_tours

end
end RailBridge.Paired
