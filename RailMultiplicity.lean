import RailWalkBudget
import CycleSquare
import FactorCuts

/-!
# Multiplicities along paths

Each rail edge can have its own integer multiplicity. Its parity agrees with the base rail value.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TourCertificate

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {L : I → List V} {R : Equiv.Perm (I × Bool)} {r : V} {k : ℕ}

private def counts (L : I → List V) (R : Equiv.Perm (I × Bool)) (r : V)
    (d : RailEdge L → ℕ) (b : I × Bool → ℕ) (u v : V) : ℕ :=
  (∑ e : RailEdge L,
    d e * edgeUse u v (railEnds L e).1 (railEnds L e).2) +
  ∑ p, b p * edgeUse u v (portCity r L p) (portCity r L (R p))

theorem railCut_edge_sum {E : Type} [Fintype E] (s t : E → V) (a : E → ℕ)
    (g : V → Bool) :
    railCut (fun u v => ∑ e, a e * edgeUse u v (s e) (t e)) g =
      ∑ e, a e * (if (g (s e) != g (t e)) = true then 1 else 0) := by
  unfold railCut
  simp_rw [← edgeUse_cut g, mul_sum]
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro u _
  exact sum_comm

omit [DecidableEq I] in
private theorem cut_counts (d : RailEdge L → ℕ) (b : I × Bool → ℕ)
    (g : V → Bool) :
    railCut (counts L R r d b) g =
      (∑ e : RailEdge L, d e *
        (if (g (railEnds L e).1 != g (railEnds L e).2) = true then 1 else 0)) +
      ∑ p, b p * (if (g (portCity r L p) != g (portCity r L (R p))) = true
        then 1 else 0) := by
  rw [← railCut_edge_sum (fun e => (railEnds L e).1) (fun e => (railEnds L e).2) d,
    ← railCut_edge_sum (portCity r L) (fun p => portCity r L (R p))]
  simp only [railCut, counts, sum_add_distrib]

private theorem parity_counts (hL : ∀ i, 2 ≤ (L i).length)
    (a : I → ℕ) (b : I × Bool → ℕ) (d : RailEdge L → ℕ)
    (he : ∀ p, Even (a p.1 + b p + b (R.symm p)))
    (hpar : ∀ e, (d e : ZMod 2) = (a e.1 : ZMod 2)) (g : V → Bool) :
    Even (railCut (counts L R r d b) g) := by
  let z := fun v => if g v = true then (1 : ZMod 2) else 0
  let D := univ.filter fun i => Even (a i)
  let S := univ.filter fun p => Odd (b p)
  have hc (u v : V) :
      ((if (g u != g v) = true then 1 else 0 : ℕ) : ZMod 2) = z u + z v := by
    unfold z
    cases hu : g u <;> cases hv : g v <;> decide
  have ha (i) : (a i : ZMod 2) = if i ∈ D then 0 else 1 := by
    by_cases h : Even (a i)
    · simp [D, h, ZMod.eq_zero_iff_even.mpr h]
    · simp [D, h, ZMod.eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp h)]
  have hd (e : RailEdge L) : (d e : ZMod 2) = if e.1 ∈ D then 0 else 1 := by
    rw [hpar, ha]
  have hs (p) : (b p : ZMod 2) = if p ∈ S then 1 else 0 := by
    by_cases h : Odd (b p)
    · simp [S, h, ZMod.eq_one_iff_odd.mpr h]
    · simp [S, h, ZMod.eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp h)]
  have hp (p : I × Bool) :
      (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1 := by
    have h := ZMod.eq_zero_iff_even.mpr (he p)
    rw [Nat.cast_add, Nat.cast_add, add_assoc, add_eq_zero_iff_eq_neg] at h
    have hn (y : ZMod 2) : -y = y := by
      rw [neg_eq_iff_add_eq_zero]
      exact twice _
    rw [hn, ha, hs, hs] at h
    simpa only [portDegree, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      using h.symm
  rw [cut_counts]
  apply ZMod.eq_zero_iff_even.mp
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hc, hd, hs,
    ite_mul, zero_mul, one_mul]
  have hr := sum_railEdges_parity L z hL r Dᶜ
  simp only [mem_compl, ite_not] at hr
  rw [hr, ← sum_filter, filter_mem_eq_inter, univ_inter,
    factor_parity R S D hp (fun p => z (portCity r L p))]
  exact twice _

private theorem positive_counts (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (a : I → ℕ) (b : I × Bool → ℕ) (d : RailEdge L → ℕ)
    (hstep : ∀ e, 0 < a e.1 → 0 < d e)
    (hmiss : ∀ e f : RailEdge L, e.1 = f.1 → d e = 0 → d f = 0 → e = f)
    (hconn : ∀ g : I × Bool → Bool,
      (∀ i, 0 < a i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q)
    (g : V → Bool) (hg : PathSubtour.Nonconstant g) :
    0 < railCut (counts L R r d b) g := by
  rw [cut_counts]
  by_contra! h
  obtain ⟨hr, hc⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have eqOf {E : Type} [Fintype E] (m : E → ℕ) (s t : E → V)
      (hz : (∑ e, m e * (if (g (s e) != g (t e)) = true then 1 else 0)) = 0)
      (e : E) (he : 0 < m e) : g (s e) = g (t e) := by
    have hzero := (sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (m i *
        (if (g (s i) != g (t i)) = true then 1 else 0)))).mp hz e (mem_univ e)
    by_contra hne
    simp [hne, he.ne'] at hzero
  have railEq (e : RailEdge L) (he : 0 < d e) :
      g (railEnds L e).1 = g (railEnds L e).2 :=
    eqOf d (fun e => (railEnds L e).1) (fun e => (railEnds L e).2) hr e he
  have one (i) (hi : 0 < a i) (v : V) (hv : v ∈ L i) : g v = g (H r L i) := by
    apply eq_head_of_eq_railEnds (fun _ : Unit => L i) g r _ () v hv
    intro e
    exact railEq ⟨i, e.2⟩ (hstep ⟨i, e.2⟩ hi)
  have same := hconn (fun p => g (portCity r L p))
    (fun i hi => (one i hi _ (D_mem r L hL i)).symm)
    (eqOf b (portCity r L) (fun p => portCity r L (R p)) hc)
  have all (v : V) : ∃ p, g v = g (portCity r L p) := by
    obtain ⟨i, hv⟩ := hcover v
    have hend : g (H r L i) = g (D r L i) := same (i, false) (i, true)
    refine ⟨(i, false), ?_⟩
    · apply eq_head_of_eq_railEnds (fun _ : Unit => L i) g r _ () v hv
      intro e
      let q : RailEdge L := ⟨i, e.2⟩
      apply Classical.byContradiction
      intro hcross
      change g (railEnds L q).1 ≠ g (railEnds L q).2 at hcross
      have hqzero : d q = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hqpos
        exact hcross (railEq q hqpos)
      let z := fun u => if g u = true then (1 : ZMod 2) else 0
      have hleft : (∑ f : RailEdge L, if f.1 ∈ ({i} : Finset I) then
          z (railEnds L f).1 + z (railEnds L f).2 else 0) = 1 := by
        rw [sum_eq_single q]
        · have hqi : q.1 = i := rfl
          simp only [mem_singleton, hqi, if_true]
          unfold z
          cases hu : g (railEnds L q).1 <;>
            cases hw : g (railEnds L q).2 <;>
            simp [hu, hw] at hcross ⊢
        · intro f _ hfq
          by_cases hfi : f.1 = i
          · have hfpos : 0 < d f := by
              apply Nat.pos_of_ne_zero
              intro hfzero
              have hqf : q.1 = f.1 := by
                change i = f.1
                exact hfi.symm
              exact hfq (hmiss q f hqf hqzero hfzero).symm
            have hfeq := railEq f hfpos
            simp only [mem_singleton, hfi, if_true]
            unfold z
            rw [hfeq]
            exact twice _
          · simp [hfi]
        · intro hnot
          simp at hnot
      have htelescope := sum_railEdges_parity L z hL r ({i} : Finset I)
      have hright : (∑ u ∈ ({i} : Finset I),
          (z ((L u).headD r) + z ((L u).getLast?.getD r))) = 0 := by
        simp only [sum_singleton]
        unfold H D at hend
        unfold z
        rw [hend]
        exact twice _
      rw [hleft, hright] at htelescope
      norm_num at htelescope
  obtain ⟨u, v, huv⟩ := hg
  obtain ⟨p, hp⟩ := all u
  obtain ⟨q, hq⟩ := all v
  exact huv (hp.trans ((same p q).trans hq.symm))

private theorem counts_load {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (d : Fin (3 * k) → RailEdge L → ℕ) (b : Fin (3 * k) → I × Bool → ℕ)
    (ha : ∀ e, (∑ j, d j e) ≤ 4 * k) (hb : ∀ p, (∑ j, b j p) ≤ 2 * k)
    (u v : V) :
    ((∑ j, counts L R r (d j) (b j) u v : ℕ) : ℝ) ≤ 4 * k * x u v := by
  have aux {E : Type} [Fintype E] (m : Fin (3 * k) → E → ℕ) (q : E → ℕ)
      (c : ℕ) (hm : ∀ e, (∑ j, m j e) ≤ c) :
      (∑ j, ∑ e, m j e * q e) ≤ c * ∑ e, q e := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro e _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hm e)
  have hr := aux d (fun e => edgeUse u v (railEnds L e).1 (railEnds L e).2) _ ha
  have hc := aux b (fun p => edgeUse u v (portCity r L p) (portCity r L (R p))) _ hb
  unfold counts
  rw [sum_add_distrib]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.add_le_add hr hc))
  have hedge (z w : V) : (edgeUse u v z w : ℝ) = edgeInd u v z w := by
    simp [edgeUse, edgeInd]
  have hsum := sum_railEdges L (edgeInd u v) univ
  simp only [mem_univ, if_true] at hsum
  rw [← CutObjectives.objective_edge_value hx.symm u v, hv _ (edgeInd_symm _ _)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hedge, hsum, portSum]
  push_cast
  exact le_of_eq (by ring)

/-- Variable step multiplicities give a walk budget. -/
theorem walk_budget_of_steps {x : V → V → ℝ}
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (a : Fin (3 * k) → I → ℕ) (b : Fin (3 * k) → I × Bool → ℕ)
    (d : Fin (3 * k) → RailEdge L → ℕ)
    (ha : ∀ e, (∑ j, d j e) ≤ 4 * k) (hb : ∀ p, (∑ j, b j p) ≤ 2 * k)
    (he : ∀ j p, Even (a j p.1 + b j p + b j (R.symm p)))
    (hpar : ∀ j e, (d j e : ZMod 2) = (a j e.1 : ZMod 2))
    (hstep : ∀ j (e : RailEdge L), 0 < a j e.1 → 0 < d j e)
    (hmiss : ∀ j (e f : RailEdge L), e.1 = f.1 →
      d j e = 0 → d j f = 0 → e = f)
    (hconn : ∀ j (g : I × Bool → Bool),
      (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b j p → g p = g (R p)) → ∀ p q, g p = g q) :
    WalkBudget x k := by
  refine ⟨fun j => counts L R r (d j) (b j), ?_, ?_, counts_load hx hv d b ha hb⟩
  · intro j u v
    simp only [counts, edgeUse_comm u v]
  intro j g hg
  have hp := positive_counts (r := r) hcover hL (a j) (b j) (d j)
    (hstep j) (hmiss j) (hconn j) g hg
  have hparity := parity_counts (r := r) hL (a j) (b j) (d j) (he j) (hpar j) g
  refine ⟨?_, hparity⟩
  change 2 ≤ railCut (counts L R r (d j) (b j)) g
  rw [Nat.even_iff] at hparity
  omega

#print axioms walk_budget_of_steps

end
end RailBridge.Subdivision
