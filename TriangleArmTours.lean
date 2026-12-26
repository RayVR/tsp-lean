import TriangleArmPorts
import RailOdd
import MetricWalkBudget

/-!
# The exact metric bound for triangles with arbitrary rail lengths

An arm at a triangle has the price of the corresponding singleton cut.
The three prices are nonnegative for every metric. They permit one list
of tours for all metrics, even when the rail lengths differ.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

variable {I : Type} [Fintype I] {L : I → ℕ}
  {R : Equiv.Perm (I × Bool)} {m budget : ℕ}

private theorem cap_price (htri : ∀ p, R (R (R p)) = p)
    (b : Fin m → I × Bool → ℕ)
    (hb : ∀ p, (∑ j, (b j p + b j (R.symm p))) ≤ budget)
    (d : I × Bool → ℝ) (hd : ∀ p, d (R p) ≤ d p + d (R (R p))) :
    (∑ j, ∑ p, (b j p : ℝ) * d p) ≤ budget * ((∑ p, d p) / 2) := by
  let u := fun p => (d p + d (R (R p)) - d (R p)) / 2
  have hu (p) : 0 ≤ u p := div_nonneg (sub_nonneg.mpr (hd p)) (by norm_num)
  have de (p) : d p = u p + u (R p) := by
    unfold u
    rw [htri]
    ring
  have total : (∑ p, d p) / 2 = ∑ p, u p := by
    simp_rw [de]
    rw [sum_add_distrib, Equiv.sum_comp R u]
    ring
  have row (j) : (∑ p, (b j p : ℝ) * d p) =
      ∑ p, ((b j p + b j (R.symm p) : ℕ) : ℝ) * u p := by
    simp only [de, mul_add, Nat.cast_add, add_mul, sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp R (fun p => (b j (R.symm p) : ℝ) * u p)]
    simp only [R.symm_apply_apply]
  simp_rw [row]
  rw [total, sum_comm, mul_sum]
  apply sum_le_sum
  intro p _
  rw [← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb p)) (hu p)

variable [DecidableEq I] {r : VarCity L} {x : VarCity L → VarCity L → ℝ}

/-- A single list of tours has the required total cost in every metric. -/
theorem TriangleArmLaw.tours (hL : ∀ i, 1 ≤ L i)
    (htri : ∀ p, R (R (R p)) = p)
    (hsize : 3 ≤ Fintype.card (VarCity L))
    (hv : VarValue r R x) (h : TriangleArmLaw L R m budget) :
    ∃ l : Fin m → List (VarCity L), (∀ j, IsTour r (l j)) ∧
      ∀ c : VarCity L → VarCity L → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
        (∑ j, pathCost c r (l j) r) ≤ budget * objective c x := by
  letI : Nontrivial (VarCity L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D, A, W, F, hp, hw, hcover, hkeep, hb, ha⟩ := h.slots
  let a := fun j => patternBase (D j) (W j) (F j)
  choose b hs he hc using fun j =>
    arm_edges htri (hp j) (hw j) (hcover j) (hkeep j)
  have hlen (i) : 2 ≤ (varRails L i).length := by
    rw [varRails_length]
    exact Nat.succ_le_succ (hL i)
  have hall (i) : ∃ t, ((varRails L i).length - 1) * t ≤
      (univ.filter fun j => a j i = 0).card ∧
      (∑ j, if a j i = 0 then 2 else a j i) ≤ budget + 2 * t := by
    rw [varRails_length, Nat.add_sub_cancel]
    exact ha i
  choose d hd using fun i => fill_path (fun j => a j i) (hall i)
  have unique (j) (e f : RailEdge (varRails L)) (hef : e.1 = f.1)
      (hez : d e.1 j e.2 = 0) (hfz : d f.1 j f.2 = 0) : e = f := by
    obtain ⟨i,s⟩ := e
    obtain ⟨u,t⟩ := f
    change i = u at hef
    subst u
    exact congrArg (Sigma.mk i) ((hd i).2.2.2 j s t hez hfz)
  choose l hl hcost using fun j => tour_of_steps r (varRails_cover L) (fun i => Nat.le_of_succ_le (hlen i))
    (a j) (b j) (fun e => d e.1 j e.2) (he j) (fun e => (hd e.1).2.1 j e.2)
    (fun e => (hd e.1).2.2.1 j e.2) (unique j) (hc j)
  refine ⟨l, hl, ?_⟩
  intro c hsym hz hn ht
  apply (sum_le_sum fun j _ => hcost j c hsym hz ht).trans
  rw [sum_add_distrib, hv c hsym, mul_add]
  apply add_le_add
  · have hh := sum_railEdges (varRails L) c univ
    simp only [mem_univ, if_true] at hh
    rw [sum_comm, ← hh, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hd e.1).1 e.2)) (hn _ _)
  refine cap_price htri b (fun p => (sum_le_sum fun j _ => hs j p).trans (hb p))
    (fun p => c (portCity r (varRails L) p) (portCity r (varRails L) (R p))) ?_
  intro p
  let v := portCity r (varRails L)
  change c (v (R p)) (v (R (R p))) ≤
    c (v p) (v (R p)) + c (v (R (R p))) (v (R (R (R p))))
  rw [htri, hsym (v p) (v (R p)), hsym (v (R (R p))) (v p)]
  exact ht _ _ _

/-- For every rational factor, the metric bound is equivalent to a finite
law on patterns. The patterns use the cubic graph before expansion. -/
theorem triangle_arm_iff (hL : ∀ i, 1 ≤ L i)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (hsize : 3 ≤ Fintype.card (VarCity L))
    (hx : SubtourFeasible x) (hv : VarValue r R x) (a t : ℕ) (ht : 0 < t) :
    (∀ c : VarCity L → VarCity L → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 2 * (a : ℝ) / t * objective c x) ↔
    ∃ q : ℕ, 0 < q ∧ TriangleArmLaw L R (t * q) (2 * (a * q)) := by
  constructor
  · intro h
    have hden (u v) : ∃ k : ℕ, (2 : ℝ) * x u v = k := by
      rcases cap_entries r (varRails L) R hsize hx hv u v with he | he | ⟨he, _⟩
      · exact ⟨0, by simp [he]⟩
      · exact ⟨2, by simp [he]⟩
      exact ⟨1, by norm_num [he]⟩
    obtain ⟨q, hq, hw⟩ := walk_packing_of_metric r hx (d := 2) (by decide) (by
      simpa only [Nat.cast_ofNat] using hden) a t ht h
    refine ⟨2 * q, by omega, triangle_arm_law_of_packing hL hR htri hx hv ?_⟩
    convert hw using 1
    push_cast
    ring
  rintro ⟨q, hq, h⟩ c hs hz hn hc
  obtain ⟨l, hl, hb⟩ := h.tours hL htri hsize hv
  obtain ⟨j, _, hmin⟩ := exists_min_image univ (fun j => pathCost c r (l j) r)
    ⟨⟨0, Nat.mul_pos ht hq⟩, mem_univ _⟩
  refine ⟨l j, hl j, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < ((t * q : ℕ) : ℝ) by positivity)
  have he : ((t * q : ℕ) : ℝ) * (2 * (a : ℝ) / t * objective c x) =
      ((2 * (a * q) : ℕ) : ℝ) * objective c x := by
    push_cast
    field_simp
    ring
  rw [he]
  apply le_trans _ (hb c hs hz hn hc)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i hi => hmin i hi

#print axioms TriangleArmLaw.tours
#print axioms triangle_arm_iff

end RailBridge.Subdivision
