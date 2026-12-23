import ManyPairs.CutWeight

/-!
# Priority for unit edges of real subtour points
-/

namespace RailBridge.Paired
open Finset FractionalCuts TSPRealTours RailFold
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {y : E → ℝ}

theorem unit_incidence (hx : SubtourFeasible (edges g y)) (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (v : V) (hd : 3 ≤ (star g v).card) :
    ((univ.filter fun e => y e = 1) ∩ star g v).card ≤ 1 := by
  have hv : ∑ e ∈ star g v, y e = 2 := by
    simpa only [degree,edges_cut,cross,star,sum_filter,mem_singleton] using hx.degree_two v
  let P := (univ.filter fun e => y e = 1) ∩ star g v
  have hp : ∑ e ∈ P, y e = (P.card : ℝ) := by
    rw [sum_congr rfl fun e he => (mem_filter.mp (mem_inter.mp he).1).2]
    simp [P]
  have hs : P ⊆ star g v := inter_subset_right
  have hl := sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => (hy e).1.le)
  rw [hp,hv] at hl
  have hcard : P.card ≤ 2 := by exact_mod_cast hl
  have hss : (star g v \ P).Nonempty := card_pos.mp (by rw [card_sdiff hs]; omega)
  have hlt : (P.card : ℝ) < 2 := by
    have ht := sum_pos (fun e _ => (hy e).1) hss
    have hsum := sum_sdiff (f := y) hs
    rw [hp,hv] at hsum
    linarith
  have hlt' : P.card < 2 := by exact_mod_cast hlt
  exact Nat.le_of_lt_succ hlt'

#print axioms unit_incidence

/-- If both sides survive deletion of v, one unit or more crosses away from v. -/
theorem support_away (hx : SubtourFeasible (edges g y))
    (f : V → Bool) (v : V) (h : ∃ x z, x ≠ v ∧ z ≠ v ∧ f x ≠ f z) :
    1 ≤ ∑ e ∈ univ \ star g v, if f (g e).1 ≠ f (g e).2 then y e else 0 := by
  obtain ⟨x,z,hxv,hzv,hxz⟩ := h
  have hf := cross_bound hx f ⟨x,z,hxz⟩
  have ht := cross_bound hx (fun i => f i ^^ decide (i = v)) ⟨x,z,by simpa [hxv,hzv] using hxz⟩
  have hv : ∑ e ∈ star g v, y e = 2 := by
    simpa only [degree,edges_cut,cross,star,sum_filter,mem_singleton] using hx.degree_two v
  linarith [cross_vertex_flip (g := g) (y := y) f v]

#print axioms support_away

/-- A cut with two edges at v and a single edge elsewhere forces a unit
on the single edge if each side contains a vertex other than v. -/
theorem unit_on_three (hx : SubtourFeasible (edges g y)) (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (f : V → Bool) (v : V) (M : Finset E) (hm : M ⊆ star g v)
    (e : E) (hf : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e M)
    (h : ∃ x z, x ≠ v ∧ z ≠ v ∧ f x ≠ f z) : y e = 1 := by
  have ht := support_away hx f v h
  apply le_antisymm (hy e).2
  rw [← sum_filter] at ht
  have hs : ((univ \ star g v).filter fun d => f (g d).1 ≠ f (g d).2) ⊆ {e} := by
    intro d hd
    have hc : d ∈ insert e M := hf ▸ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
    exact mem_singleton.mpr ((mem_insert.mp hc).resolve_right fun hh =>
      (mem_sdiff.mp (mem_filter.mp hd).1).2 (hm hh))
  exact (ht.trans (sum_le_sum_of_subset_of_nonneg hs
    (fun e _ _ => (hy e).1.le))).trans_eq (sum_singleton _ _)

#print axioms unit_on_three

/-- An even spanning walk for all real subtour points of maximum support degree four.
The bound also controls unequal prices on the support. -/
theorem real_support_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hx : SubtourFeasible (edges g y)) (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (w : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤
        4 * Fintype.card V * a + ∑ e, max (w e - a) (4 * (w e - a)) := by
  have hc := support_mincut (cross_bound hx) hy
  by_cases hex : ∃ v, 3 ≤ (star g v).card
  · obtain ⟨z,hz,hlo,hhi,heq⟩ := price_deviation hl hd w a
    rw [← heq]
    exact priority_cost g hl hc hex (univ.filter fun e => y e = 1)
      (unit_incidence hx hy)
      (fun f hf e he => mem_filter.mpr ⟨mem_univ e,unit_on_two (cross_bound hx) hy f hf e he⟩)
      (fun f v M hm _ e _ hf h => mem_filter.mpr
        ⟨mem_univ e,unit_on_three hx hy f v M hm e hf h⟩)
      w z ha hz (fun e _ => hlo e) (fun e => Or.inl (hhi e))
  exact degree_two_cost g hl hc hex w ha

#print axioms real_support_cost

variable {c : V → V → ℝ}

/-- The price estimate includes unit edges, even at vertices with four neighbors. -/
theorem tour_of_fractional_support [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hx : SubtourFeasible (edges g y)) (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (o : V)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {a : ℝ} (ha : 0 ≤ a) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*a ≤ 4 * objective c (edges g y) +
      ∑ e, (max (c (g e).1 (g e).2 - a) (4 * (c (g e).1 (g e).2 - a)) -
        4 * y e * (c (g e).1 (g e).2 - a)) := by
  obtain ⟨X,F,heven,hh,hw⟩ := real_support_cost g hl hd hx hy
    (fun e => c (g e).1 (g e).2) ha
  obtain ⟨l,ht,hle⟩ := parity_completion_tour o heven hh
  refine ⟨l,ht,((add_le_add_right (mul_le_mul_of_nonneg_left (hle c cs cz ct)
    (show (0 : ℝ) ≤ 3 by norm_num)) _).trans hw).trans_eq ?_⟩
  have he : ∑ e, y e * a = Fintype.card V * a := by
    rw [← edges_cost g y (c := fun _ _ => a) (fun _ _ => rfl),objective]
    simp_rw [← mul_sum,hx.row_sum]
    simp
    ring
  rw [edges_cost g y cs,sum_sub_distrib]
  simp_rw [mul_sub, mul_assoc (4 : ℝ) (y _)]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,he]
  ring

#print axioms tour_of_fractional_support

end
end RailBridge.Paired
